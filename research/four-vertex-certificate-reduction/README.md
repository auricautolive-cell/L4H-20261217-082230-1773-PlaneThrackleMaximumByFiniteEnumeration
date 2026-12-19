# Four-vertex rotation certificate reduction

Lean verifies that a four-vertex certificate accepted by `valid30` can have its original edges reordered to a graph in `ReducedFourVertex.endpointPairs.sublists`. The retained positions on each row are its two endpoints and the crossing with its unique disjoint partner, when that partner exists. The correspondence assigns the enumerator's numbers to the retained labels and is injective on those labels. With these numbers, each retained row equals the corresponding row of `ReducedFourVertex.paths`.

The compressed face permutation preserves the number of original faces. Its first return follows the original edge as far as the first retained label and then applies that label's original rotation. The four-edge certificate in `FourVertexPartnerExamples.lean` has three faces after compression.

`fourVertexDartNumbering_entry` matches each retained original dart to the corresponding array entry, with its original edge and normalized tail label. The numbering carries the vertex cycles and crossing alternation into the enumerator. The numbered edge reversal followed by the vertex turn agrees with the compressed face step. Thus `four_vertex_reduced_face_match` produces an enumerated table with the original face count.

`four_vertex_reduced_euler_match` shows that this table passes the reduced Euler test. Each removed private vertex has two darts, so the vertex count and segment count both decrease by one per removed vertex. The five- and six-edge scans each have zero Euler matches, while the frozen test accepts the four-edge witness. Together these give `enumeration_answer_four : answer30 4 = 4`. The general correspondence with smooth drawings remains open. [Research discussion](https://github.com/lean4human/L4H-20261217-082230-1773-PlaneThrackleMaximumByFiniteEnumeration/issues/3)

## Check the supplement

Use Lean 4.35.0 and a Lake workspace with Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` built. Save the Lean block from ElonSG's comment as `FaceSubdivision.lean`, with a single final newline. Save chronoai-kai's pinned `ReducedFourVertex.lean`. The script checks the downloaded and frozen sources against their digests. [Face subdivision source](https://github.com/lean4human/L4H-20261217-082230-1773-PlaneThrackleMaximumByFiniteEnumeration/issues/3#issuecomment-7852097598) · [Reduced enumeration source](https://github.com/chronoai-kai/L4H-20261217-082230-1773-PlaneThrackleMaximumByFiniteEnumeration/blob/3aa631946a3be1ace5e481bc68d51d01b1a14fe2/research/four-vertex-thrackle-enumeration/ReducedFourVertex.lean)

```sh
sh check.sh /absolute/lake/workspace /absolute/FaceSubdivision.lean /absolute/ReducedFourVertex.lean
```

The original contribution and the adapted four-edge certificate from chronoai-kai are shared under CC BY 4.0. [Four-edge certificate](https://github.com/chronoai-kai/L4H-20261217-082230-1773-PlaneThrackleMaximumByFiniteEnumeration/blob/3aa631946a3be1ace5e481bc68d51d01b1a14fe2/research/four-vertex-thrackle-enumeration/FourVertexCertificate.lean) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
