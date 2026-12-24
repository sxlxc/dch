module

public import DCH.Unified.Bootstrap.Functor.Job
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)

open FunctorEpoch CostShadow

variable {ts ts' pool f : Rows 12} {dir : TicketState} {p : Point} {s t : Mem J S}
  {l : Layout j} {desk : EditStore} {cs : List SCall} {u' : Phase M hp j}
variable {a d : RunImage S} {v w : Mem J S} {q : Job S j}

theorem stage_args (r : StageBank x l s w)
    (first : w.reg (low J S (rX 2)) = desk.reg 45)
    (pool : w.reg (low J S (rY 2)) = desk.reg 5)
    {i} (pin : w.reg (saved J S 10) = .ptr i)
    (nodes : a.l.nodes = x.nav.nodes) (root : a.l.root = x.nav.root) :
    RunArgs a j i desk (callStore w (runSrc J S)) :=
  run_ports first pool (r.bank 13 (by decide) (by decide) (by decide) (by decide)) pin
    ((r.bank 7 (by decide) (by decide) (by decide) (by decide)).trans nodes.symm)
    ((r.bank 9 (by decide) (by decide) (by decide) (by decide)).trans root.symm)

theorem Issued.enrolled (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (sep : ts.Disjoint x.rest) (sep' : ts'.Disjoint x.rest)
    (same : SameTicketFields ts ts') (keys : ts'.keys = ts.keys) (cl : Closed6 ts'.keys ts') :
    Enrolled (u.book.intern p).ret u.data.idx ⟨x.nav, ts' ∪ x.rest, x.slot⟩ ts' dir
      x.lo x.hi x.lineHead x.lineOrder u.book.next := by
  refine move_nav (iss.navigation ok sep) sep sep' keys.symm.subset cl (points_extra same)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i _ w rd
  obtain ⟨v, read, keep⟩ := same _ _ rd
  exact ⟨v, read, keep 6 (by decide) (by decide) (by decide)⟩

theorem LineResult.capacity {lo hi order frame}
    (res : LineResult u x p dir ts a ts' lo hi order v w frame) (ok : Valid J cp u x amount) :
    a.cap = x.runImage.cap := by
  have hn := (res.ready ok).nav
  rw [named_extension u (u.book.intern_ok p).1] at hn
  exact (PolyNavSplit.fleetCap_eq_history hn.bkt _ hn.resEq
    (fun k hk => (hn.liveHeads k).mpr (List.mem_toFinset.mp hk))).trans
    (PolyNavSplit.fleetCap_eq_history ok.nav.bkt _ ok.nav.resEq
      (fun k hk => (ok.nav.liveHeads k).mpr (List.mem_toFinset.mp hk))).symm

theorem Staged.final_bank (h : Staged u s t x u' p cs f q)
    (ret : Returned t w d.l.nodes d.l.root) (rest : Rows 12) :
    ∀ k, w.reg (saved J S k) = (q.image t d rest).bank k := by
  have root : x.layout.header = q.layout.header := Word.ptr.inj h.rep.root
  intro k
  by_cases k7 : k = 7
  · subst k; exact ret.nodesAt
  by_cases k9 : k = 9
  · subst k; exact ret.rootAt
  by_cases k10 : k = 10
  · subst k; exact ret.zero
  rw [ret.bank k k7 k9 k10]
  by_cases k5 : k = 5
  · subst k; exact h.regs.anchor
  by_cases k8 : k = 8
  · subst k; rfl
  by_cases low : k.val < 4
  · have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases e with rfl | rfl | rfl | rfl <;> rfl
  rw [h.regs.bank k (by omega) k5 k8 k10]
  fin_cases k <;> simp_all only [Fin.isValue, Fin.zero_eta, Fin.reduceFinMk,
    Nat.reduceLT, not_true_eq_false, not_false_eq_true, Image.bank, Image.head,
    Image.last, Job.image, h.last]

end DCH.Unified.Bootstrap.Functor
