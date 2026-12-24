module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Window
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep.Legacy
open PointerMachine DisjointCore DisjointCoreWindow SpineBack SpineCore MergerBands
open DCH.Unified.JoinDelete

/-- Each polarity supplies the dirty head and limit, cut head and tail,
and the clipped head and exclusive stop. -/
def lanePorts (w : Window) (b : Bool) : Fin 6 → Word :=
  ![SpineCore.Init.Ends.first (w.dirty b), w.limit b,
    SpineCore.Init.Ends.first (w.cuts b).mid, cutStop (w.cuts b).mid,
    SpineCore.Init.Ends.first (w.clipped b), SpineCore.Init.Ends.first (w.stop b)]

/-- Positions 6 and 7 of the saved extraction bank supply the two exterior
neighbors. The threaded spine contributes its independent head and tail. -/
def windowPorts (w : Window) (s : ArchivePath.State) : Fin WindowWidth → Word :=
  ![s.reg 6, s.reg 7, front (w.sites.post.tail.map SiteData.addr),
    front w.fresh, optPtr w.fresh.getLast?, .nil,
    lanePorts w false 0, lanePorts w false 1, lanePorts w false 2, lanePorts w false 3,
    lanePorts w false 4, lanePorts w false 5,
    lanePorts w true 0, lanePorts w true 1, lanePorts w true 2, lanePorts w true 3,
    lanePorts w true 4, lanePorts w true 5]

def pinRoute (head stop : Fin WindowWidth) (i : Fin 35) : Source WindowWidth :=
  if i = 16 then .copy stop else
  if i = 18 then .first head (.copy stop) else
  if i = 19 then bandHead else
  if i = 21 then .copy 2 else .nil

def pinPairRoute (i : Fin PinWidth) : Source WindowWidth :=
  Fin.addCases (m := 35) (n := 35) (pinRoute 10 11) (pinRoute 16 17) i

def refreshRoute (i : Fin (FirstWidth+PinWidth)) : Source WindowWidth :=
  Fin.addCases (m := FirstWidth) (n := PinWidth) firstRoute pinPairRoute i

def windowRoute (i : Fin R_refresh) : Option (Source WindowWidth) :=
  Fin.addCases (m := WipeWidth) (n := FirstWidth+PinWidth)
    (some ∘ wipePairRoute) (some ∘ refreshRoute) i

def prepWindowRoutine : Routine (WindowWidth+R_refresh) 10 := routeRoutine 5 windowRoute

end DCH.Unified.Merger.PhysMergerFinal.BackPrep.Legacy
