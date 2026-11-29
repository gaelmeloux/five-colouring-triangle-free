# Externally reported results

**None is archived for this release candidate.** No result produced outside the machine of `../local/` has been received in a form that can be archived. In particular, no Comparator Live output exists for this repository. A result reported later will be added here verbatim, with its date and source, and cross-checked against the local exports before any use.

## Observation of Comparator Live (not a verification result)

Comparator Live (`https://comparator.live.lean-lang.org`) accepts a challenge and a solution in one HTTP request to `/comparator/api/start`. On 29 November 2026 a request of 280,083 bytes was sent, containing a trivial dummy challenge and solution padded with comments. The server answered `413 Payload Too Large` before starting any check. The site's page reports this case as "Unexpected error initializing verification", with "No output generated" as the output. After submitting `Solution.lean` (265,422 bytes), the user saw "No output generated", which is consistent with this limit. That submission itself was not observed from here.

The R-000 solution of 86,760 bytes was accepted by the same site on 28 November 2026. The exact limit is therefore between about 87 KB and 280 KB. It was not measured further. `Playground/TriangleFreeSix_Compact.lean` (134,449 bytes) is provided for that site. It is not known whether it fits under the limit.
