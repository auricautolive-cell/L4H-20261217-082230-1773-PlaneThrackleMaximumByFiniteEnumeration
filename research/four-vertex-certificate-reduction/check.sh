#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
  printf '%s\n' 'Usage: sh check.sh ABSOLUTE_LAKE_WORKSPACE ABSOLUTE_FACE_SUBDIVISION_SOURCE ABSOLUTE_REDUCED_FOUR_VERTEX_SOURCE' >&2
  exit 2
fi

workspace=$1
subdivision=$2
enumeration=$3
source_dir=$(cd "$(dirname "$0")" && pwd)
target="$source_dir/../../lean/targets/proposition/Target.lean"

test "$(git -C "$workspace/.lake/packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
printf '%s  %s\n' \
  12c8ac726284f193968ad00c6cb53183edcb0f4a9838ca1763b213a07a3af75c "$target" \
  b75f789d30f86d7d74baacd657d6d8f0b18cf3d08e66085c48c1bb4922ad4736 "$subdivision" \
  e21d81d529db4c05201797a40650e441126e032c1fe154bb9992b90806055b37 "$enumeration" |
  shasum -a 256 -c -

work=$(mktemp -d "${TMPDIR:-/tmp}/four-vertex-certificate.XXXXXX")
trap 'rm -rf "$work"' EXIT
cp "$target" "$work/Target.lean"
cp "$subdivision" "$work/FaceSubdivision.lean"
cp "$enumeration" "$work/ReducedFourVertex.lean"
export LEAN_PATH="$work"
cd "$workspace"
case "$(lake env lean --version)" in
  'Lean (version 4.35.0,'*) ;;
  *) printf '%s\n' 'This supplement uses Lean 4.35.0.' >&2; exit 1 ;;
esac
for module in Target FaceSubdivision ReducedFourVertex; do
  lake env lean --root="$work" --trust=0 -DwarningAsError=true \
    -o "$work/$module.olean" "$work/$module.lean"
done
for module in EdgeReindexing CrossingPartners PrivateSubdivisionRotation SuppressDart \
    PrivateFaceCompression FaceMeetsRetainedLabel FirstReturnPermutation CompressedFaceCount \
    CompressedFaceStep FourVertexEdgeList RetainedPathPositions FourVertexLabels FourVertexPathMatch \
    ReducedFaceMarking RetainedDartPosition CompressedDartPosition FlattenedListIndex \
    ReducedDartOrder RetainedCertificateRotation CompressedEdgeReversal FourVertexDartNumbering \
    CycleOrder ReducedVertexCycles NumberedFaceTable NumberedCertificateRotation \
    EulerCountReduction FourVertexFaceMatch FourVertexPartnerExamples FourVertexAnswer; do
  lake env lean --root="$source_dir" --trust=0 -DwarningAsError=true \
    -o "$work/$module.olean" "$source_dir/$module.lean"
done
lake env lean --root="$source_dir" --trust=0 -DwarningAsError=true "$source_dir/ReducedFaceExample.lean"
