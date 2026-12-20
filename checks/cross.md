# Checks for disjoint representatives and the order bound

Run both commands from the repository root with Node.js 18 or newer.
No packages, input files or network access are required.

```sh
node checks/three-cross.js
node checks/order15.js
```

Each script prints one JSON record and exits unsuccessfully if a
mathematical check or a regression check fails. Counts include repetitions.

* `three-cross.js` generates minimal triple families of point
  transversal number three. For every choice of an exceptional triangle
  outside the excluded case of three disjoint triples, it checks that
  a cut of cost at most 22 exists. Expect 20,982 recursive calls, 16,815
  terminal families, one exclusion and 869,044 triangle choices. The
  report gives the number of tested families and the maximum of the
  minimum costs at each order.
* `order15.js` searches for the possible intersecting shadows
  on seven points containing no row, together with the absent pairs.
  Expect 5,353 search nodes and 534 solutions. Six use each pair
  once. The other 528 use each pair of a six-point support twice and
  pass the marked-pair checks.

The full set of seven-point assignments is stored separately from
the seven-bit point masks. The paper gives a direct graph argument
for the last pair link.
