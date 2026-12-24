module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitSwap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay
open scoped Classical

variable {s t u v : State} {g : Heap} {y z : SiteData} {w : Word}
  {S T : Finset Point} {H : Finset Shortcut} {j : Job S T H}
  {l r : ColumnRay.Shot} {i n : ℕ}

theorem Fork.swapped (fork : Fork s t j w g n i l r)
    (reg : v.reg = t.reg) (west : Written v.heap l true y) (east : Written v.heap r false z)
    (go : swapTop.Runs v u 9 v.size) :
    (∃ a b, u.heap.lookup y.addr = some (siteRow y l.p l.q a b r.work)) ∧
    (∃ a b, u.heap.lookup z.addr = some (siteRow z r.p r.q a b (.ptr y.addr))) ∧
    Changes [y.addr,z.addr] v.heap u.heap ∧
    (∀ {win}, Wing.Guards v.heap l r win → Wing.Guards u.heap l r win) := by
  obtain ⟨_,_,_,br,_⟩ := fork
  obtain ⟨ya,za,_⟩ := west.headers east
  obtain ⟨a,b,hl⟩ := west.2.1
  obtain ⟨d,e,hr⟩ := east.2.1
  have link : l.work = .ptr z.addr := by
    have eq := br.link
    rw [field,br.left.site,←za] at eq
    exact eq
  have ne : y.addr ≠ z.addr := by
    rw [ya,za]
    exact fun eq => br.separate (a:=l.site.addr) (by simp [Shot.cells]) (by rw [eq];simp [Shot.cells])
  have ptr : v.reg (port 0) = .ptr y.addr := by rw [reg,ya];exact br.head
  rw [link] at hl
  obtain ⟨left,right,change⟩ := swap_rows go ptr ne hl hr
  refine ⟨⟨_,_,left⟩,⟨_,_,right⟩,change,?_⟩
  rintro win ⟨one,two,three,four⟩
  rw [ya] at hl left
  rw [za] at hr right
  simp [field,hl,hr,siteRow] at one two three four
  constructor <;> simp [field,left,right,siteRow,one,two,three,four]

end DCH.Unified.Merger.TwoPhaseEngine.Refine
