let describe, equal_string = Test.(describe, equal_string)

let () =
  describe "infoview_assets" @@ fun it ->
  let read path = In_channel.with_open_bin path In_channel.input_all in
  it "should embed the checked-in build byte for byte" (fun () ->
      equal_string
        ~expected:(read "../dist/index.html")
        Infoview_bridge.Infoview_assets.index_html;
      equal_string
        ~expected:(read "../dist/infoview.js")
        Infoview_bridge.Infoview_assets.infoview_js;
      equal_string
        ~expected:(read "../dist/infoview.css")
        Infoview_bridge.Infoview_assets.infoview_css)
