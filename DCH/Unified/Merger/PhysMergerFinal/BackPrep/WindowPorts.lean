module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Route
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Args
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DisjointCore DisjointCoreWindow SpineBack SpineCore MergerBands
open DCH.Unified.JoinDelete

abbrev WindowWidth := 18

/-- Each polarity supplies the dirty head and limit, cut head and tail,
and the initial upper-lane cursor. No end cursor is needed. -/
def lanePorts (w : Window) (b : Bool) : Fin 6 → Word :=
  ![SpineCore.Init.Ends.first (w.dirty b), w.limit b,
    SpineCore.Init.Ends.first (w.cuts b).mid, cutStop (w.cuts b).mid,
    w.limit b, .nil]

/-- Positions 6 and 7 of the saved extraction bank supply the two exterior
neighbors. The threaded spine contributes its independent head and tail. -/
def windowPorts (w : Window) (s : ArchivePath.State) : Fin WindowWidth → Word :=
  ![s.reg 6, s.reg 7, front (w.sites.post.tail.map SiteData.addr),
    front w.fresh, optPtr w.fresh.getLast?, .nil,
    lanePorts w false 0, lanePorts w false 1, lanePorts w false 2, lanePorts w false 3,
    lanePorts w false 4, lanePorts w false 5,
    lanePorts w true 0, lanePorts w true 1, lanePorts w true 2, lanePorts w true 3,
    lanePorts w true 4, lanePorts w true 5]

structure WindowSaved (w : Window) (s : ArchivePath.State) : Prop where
  after_ : s.reg 6 = front w.right
  before : s.reg 7 = optPtr w.left.getLast?

abbrev WipeWidth := 16+16
abbrev FirstWidth := (16+16)+16+(16+16)
abbrev PinWidth := 35+35

def wipeRoute (head limit : Fin WindowWidth) : Fin 16 → Source WindowWidth :=
  ![.copy limit, .first head (.copy limit), .nil, .nil, .nil, .nil, .nil, .nil,
    .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil]

def forwardRoute : Fin 16 → Source WindowWidth :=
  ![.copy 4,.copy 0,.copy 1,.first 3 (.copy 0),.nil,.nil,.nil,.nil,
    .nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def reverseRoute : Fin 16 → Source WindowWidth :=
  ![.copy 3,.copy 1,.copy 0,.first 4 (.copy 1),.nil,.nil,.nil,.nil,
    .nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def bandHead : Source WindowWidth := .first 1 (.first 3 (.copy 0))
def ownerRoute : Fin 16 → Source WindowWidth :=
  ![.copy 2,bandHead,.nil,.zero,.nil,.nil,.nil,.nil,
    .nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def cutRoute (head tail : Fin WindowWidth) : Fin 16 → Source WindowWidth :=
  ![.copy tail,.copy head,.nil,.nil,.nil,.nil,.nil,.nil,
    .nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def pinRoute (head _stop : Fin WindowWidth) (i : Fin 35) : Source WindowWidth :=
  if i = 18 then .copy head else
  if i = 19 then .first 3 (.copy 0) else
  if i = 21 then .copy 0 else .nil

def wipePairRoute (i : Fin WipeWidth) : Source WindowWidth :=
  Fin.addCases (m := 16) (n := 16) (wipeRoute 6 7) (wipeRoute 12 13) i

def spliceRoute (i : Fin (16+16)) : Source WindowWidth :=
  Fin.addCases (m := 16) (n := 16) forwardRoute reverseRoute i

def publishRoute (i : Fin ((16+16)+16)) : Source WindowWidth :=
  Fin.addCases (m := 16+16) (n := 16) spliceRoute ownerRoute i

def cutPairRoute (i : Fin (16+16)) : Source WindowWidth :=
  Fin.addCases (m := 16) (n := 16) (cutRoute 8 9) (cutRoute 14 15) i

def firstRoute (i : Fin FirstWidth) : Source WindowWidth :=
  Fin.addCases (m := (16+16)+16) (n := 16+16) publishRoute cutPairRoute i

def pinPairRoute (i : Fin PinWidth) : Source WindowWidth :=
  Fin.addCases (m := 35) (n := 35) (pinRoute 10 11) (pinRoute 16 17) i

def refreshRoute (i : Fin (FirstWidth+PinWidth)) : Source WindowWidth :=
  Fin.addCases (m := FirstWidth) (n := PinWidth) firstRoute pinPairRoute i

def windowRoute (i : Fin R_refresh) : Option (Source WindowWidth) :=
  Fin.addCases (m := WipeWidth) (n := FirstWidth+PinWidth)
    (some ∘ wipePairRoute) (some ∘ refreshRoute) i

def prepWindowRoutine : Routine (WindowWidth+R_refresh) 10 := routeRoutine 5 windowRoute

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
