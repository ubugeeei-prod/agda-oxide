# Check the endpoints of a transported record field

After 0917484f3 register the existing projection and dependent
field checks beside the code for projections and field telescopes.
Reuse the same pair declaration in the projection and eta cases.

For transport, compare projecting after moving a box along P with
moving its field along P. Agda 2.8.0 with --double-check and the
reference checker accepted the path on b. Replacing b with c in
the path body failed at the first endpoint in both checkers.

The release records and eta differential suites passed.
No package count changes.
