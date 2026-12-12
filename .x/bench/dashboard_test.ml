let describe, require = Test.(describe, require)
let invalid_argument = Test.invalid_argument

let () =
  describe "dashboard" @@ fun it ->
  let verification ?(modules = 4) ?(specifications = 4) ?(tested = 4)
      ?(date = "2026-12-10T15:30:00Z") () =
    Json.object_
      [
        ("schema", Json.int 1);
        ("date", Json.string date);
        ("modules", Json.int modules);
        ("specifications", Json.int specifications);
        ("tested_modules", Json.int tested);
        ("native_cases", Json.int 20);
      ]
  in

  let compatibility ?(schema = 1) ?(revision = "f1027780123456789")
      ?(total = 2919) ?(accepted = 810) ?(incomplete = 0)
      ?(working_tree = false) ?fixtures () =
    let details =
      match fixtures with
      | None -> []
      | Some rows -> [ ("fixtures", Json.array rows) ]
    in
    Json.object_
      (details
      @ [
          ("schema", Json.int schema);
          ("compiler_revision", Json.string revision);
          ("working_tree", Json.bool working_tree);
          ( "summary",
            Json.object_
              [
                ("date", Json.string "2026-12-10");
                ("total", Json.int total);
                ("accepted", Json.int accepted);
                ("incomplete", Json.int incomplete);
              ] );
        ])
  in

  let fixture ?warnings ?(resource = 0) ?(timeout = 0) name total accepted
      rejected =
    let details =
      match warnings with
      | None -> []
      | Some n -> [ ("accepted_with_warnings", Json.int n) ]
    in
    Json.object_
      (details
      @ [
          ("name", Json.string name);
          ("total", Json.int total);
          ("accepted", Json.int accepted);
          ("rejected", Json.int rejected);
          ("resource", Json.int resource);
          ("io", Json.int 0);
          ("internal", Json.int 0);
          ("timeout", Json.int timeout);
          ("output_limit", Json.int 0);
          ("process_failure", Json.int 0);
        ])
  in

  let csv =
    "workload,pair,order,variant,wall_ns,instructions,cycles,peak_rss_bytes\n\
     properties_32,1,1,after,1000000000,3,4,5\n\
     properties_32,1,2,before,12000000000,3,4,5\n\
     properties_8,1,1,before,90000000000,3,4,5\n\
     properties_32,2,1,before,16000000000,3,4,5\n\
     properties_32,2,2,after,3000000000,3,4,5\n"
  in

  let render ?(verification = verification ())
      ?(compatibility = compatibility ()) ?(serial = csv) () =
    Dashboard.render ~verification ~compatibility ~serial
  in

  let reject_fixtures fixtures =
    let compatibility = compatibility ~fixtures () in
    invalid_argument (fun () -> ignore (render ~compatibility ()))
  in

  let contains text part = require (Test.contains text part) part in
  it "should ensure that metrics retain their scope and missing measurements"
    (fun () ->
      let svg = render () in
      List.iter (contains svg)
        [
          "<svg ";
          "<title id=\"title\">agx measured progress</title>";
          "Measured progress</text>";
          "Verification · 2026-12-10</text>";
          "4 / 4 modules have tests";
          "modules with safe specifications";
          "810 / 2,919";
          "20</text>";
          "named behavior tests</text>";
          "pinned modules accepted · f102778</text>";
          "Coverage indicators count modules and cases";
          "refinement: open";
          "Serial checking</text>";
          "32 roots importing Data.Nat.Properties</text>";
          "Median wall time · 2 paired runs";
          "<rect class=\"before\"";
          "<rect class=\"after\"";
          "Before · 14.00 s";
          "Shared · 2.00 s";
          "7.0×";
          "</svg>";
        ]);
  it "should keep the test and specification inventories distinct" (fun () ->
      let verification =
        verification ~modules:138 ~specifications:100 ~tested:98 ()
      in
      let svg = render ~verification () in
      contains svg ">100 / 138</text>";
      contains svg ">98 / 138 modules have tests");
  it "should refuse an empty or oversubscribed module inventory" (fun () ->
      List.iter
        (fun verification ->
          invalid_argument (fun () -> ignore (render ~verification ())))
        [
          verification ~modules:0 ~specifications:0 ~tested:0 ();
          verification ~specifications:5 ();
          verification ~tested:5 ();
        ]);
  it "should ensure that missing measurements fail closed" (fun () ->
      invalid_argument (fun () ->
          ignore (render ~verification:(Json.object_ []) ()));
      invalid_argument (fun () -> ignore (render ~serial:"" ()));
      invalid_argument (fun () ->
          ignore
            (render
               ~serial:(csv ^ "properties_32,3,1,before,14000000000,3,4,5\n")
               ()));
      invalid_argument (fun () ->
          ignore (render ~compatibility:(compatibility ~schema:2 ()) ())));
  it
    "should allow every accepted module to warn and every other check to be \
     incomplete" (fun () ->
      let single =
        compatibility ~total:1 ~accepted:1 ~revision:"f102778"
          ~fixtures:[ fixture ~warnings:1 "a" 1 1 0 ]
          ()
      in
      contains (render ~compatibility:single ()) ">1 / 1</text>";
      let pending = compatibility ~incomplete:2109 () in
      contains (render ~compatibility:pending ()) "2,109 incomplete";
      invalid_argument (fun () ->
          ignore (render ~compatibility:(compatibility ~incomplete:2110 ()) ())));
  it "should display incomplete checks separately from accepted modules"
    (fun () ->
      let svg = render ~compatibility:(compatibility ~incomplete:118 ()) () in
      contains svg "810 / 2,919";
      contains svg "118 incomplete");
  it "should require two distinct execution slots for each serial pair"
    (fun () ->
      let before = "properties_32,3,1,before,20000000000,3,4,5\n" in
      let after = "properties_32,3,2,after,5000000000,3,4,5\n" in
      let serial = csv ^ after ^ before in
      let svg = render ~serial () in
      contains svg "Median wall time · 3 paired runs";
      contains svg "Before · 16.00 s";
      contains svg "Shared · 3.00 s";
      List.iter
        (fun extra ->
          invalid_argument (fun () -> ignore (render ~serial:(csv ^ extra) ())))
        [
          before ^ "properties_32,3,1,after,1,3,4,5\n";
          before ^ "properties_32,3,3,after,1,3,4,5\n";
          before ^ "properties_32,3,2,before,1,3,4,5\n";
          before ^ "properties_32,3,2,unknown,1,3,4,5\n";
          before ^ after ^ before ^ after;
          "properties_32,0,1,before,1,3,4,5\nproperties_32,0,2,after,1,3,4,5\n";
          before ^ "properties_32,3,2,after,0,3,4,5\n";
        ]);
  it "should reject inconsistent or dirty compatibility snapshots" (fun () ->
      invalid_argument (fun () ->
          ignore
            (render ~compatibility:(compatibility ~incomplete:max_int ()) ()));
      invalid_argument (fun () ->
          ignore
            (render ~compatibility:(compatibility ~working_tree:true ()) ())));
  it "should reconcile incomplete outcomes without counting warnings twice"
    (fun () ->
      let fixtures =
        [
          fixture ~warnings:5 ~resource:2 "a" 800 798 0;
          fixture ~timeout:1 "b" 2119 12 2106;
        ]
      in
      Test.equal_string
        ~expected:(render ~compatibility:(compatibility ~incomplete:3 ()) ())
        (render ~compatibility:(compatibility ~incomplete:3 ~fixtures ()) ()));
  it "should reject stale summaries even when every fixture balances" (fun () ->
      List.iter
        (fun row -> reject_fixtures [ row ])
        [
          fixture "a" 2918 810 2108;
          fixture "a" 2919 809 2110;
          fixture ~resource:1 "a" 2919 810 2108;
        ]);
  it "should reject ambiguous inventories and inconsistent outcome counts"
    (fun () ->
      List.iter reject_fixtures
        [
          [];
          [ fixture "" 2919 810 2109 ];
          [ fixture "a" 2919 810 2109; fixture "b" 0 0 0 ];
          [ fixture "a" 810 810 0; fixture "a" 2109 0 2109 ];
          [ fixture "a" 2919 810 2108 ];
          [ fixture ~warnings:811 "a" 2919 810 2109 ];
          [ fixture ~resource:max_int ~timeout:max_int "a" 2919 810 2111 ];
        ]);
  it "should ensure that SVG metadata is escaped" (fun () ->
      let verification = verification ~date:"<script>&\"" () in
      contains (render ~verification ()) "&lt;script&gt;&amp;&quot;")
