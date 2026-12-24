module
public import DCH.Unified.Merger.SpineCore.Mask
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open TieBookWrapper (Mem Micro)
open FingerTree24Mut (Step)

inductive Phase where
  | lane | site | cut

abbrev Entry := ℕ × Option ℕ

def Phase.patch : Phase → Entry → Patch
  | .lane, (i,k) => ⟨k.getD i,8,8⟩
  | .site, (i,none) => ⟨i,7,8⟩
  | .site, (_,some k) => ⟨k,6,7⟩
  | .cut, (i,_) => ⟨i,8,9⟩

def Phase.link : Phase → Fin 10
  | .cut => 2
  | _ => 1

def Phase.access : Phase → Entry → Row → Prop
  | .lane, (i,k), row => row 2 = .ptr (k.getD i)
  | .site, (_,k), row => row 5 = optPtr k
  | .cut, (_,k), _ => k = none

def laneEntry (v : Loc) : Entry := (v.addr,some v.cache)
def siteEntry (z : SiteData) : Entry := (z.addr,z.owner.map OwnerRec.addr)
def cutEntry (c : Cut) : Entry := (c.addr,none)

def jobs (x : Data) (b : Bool) : Phase → List Entry
  | .lane => (x.lane b).map laneEntry
  | .site => (x.archive b).map siteEntry
  | .cut => (x.cuts b).map cutEntry

def schedule (x : Data) :=
  (jobs x false .lane).map Phase.lane.patch ++
  ((jobs x true .lane).map Phase.lane.patch ++
  ((jobs x false .site).map Phase.site.patch ++
  ((jobs x true .site).map Phase.site.patch ++
  ((jobs x false .cut).map Phase.cut.patch ++
  ((jobs x true .cut).map Phase.cut.patch ++ [])))))

def head (xs : List Entry) := front (xs.map Prod.fst)

structure Ready (g : Heap) (p : Phase) (e : Entry) (w : Word) : Prop where
  read : ∃ row, g.lookup e.1 = some row ∧ row p.link = w ∧ p.access e row
  vacant : (p.patch e).Vacant g

def Path (g : Heap) (p : Phase) : List Entry → Prop
  | [] => True
  | e::es => Ready g p e (head es) ∧ Path g p es

namespace Clear

def action : Phase → Micro
  | .lane => .seq (.read 0 2 2) (.write 2 8 8)
  | .site => .seq (.read 0 5 2) (.ifEq 2 8
      (.seq (.write 0 7 8) (.write 0 8 8))
      (.seq (.write 2 6 8) (.write 2 7 8)))
  | .cut => .seq (.write 0 8 8) (.write 0 9 8)

def tick (p : Phase) : Micro :=
  .seq (.read 0 p.link 1) (.seq (action p) (.copy 1 0))

def loop (p : Phase) := repeatWhileNeq 0 8 8 ((tick p).toRoutine 8)

def Kept (s t : Mem) := ∀ i : Fin 16, 8 ≤ i.val → t.reg i = s.reg i

end Clear

end DCH.Unified.Merger.SpineCore
