module
public import DCH.Unified.Merger.PhysMergerFinal.PatchSign
public import DCH.Unified.Merger.PhysMergerFinal.PatchSpan
public import DCH.Unified.Merger.TwoPhaseEngine.PatchWalk
import Mathlib.Tactic

/-! At most 24 sites need initial classification. A pass over the
replacement packet for each endpoint has linear cost in the packet
length. The padded column tree is left intact. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.Unified.JoinDelete (ifEq_true)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  (w : Work root I J K G u b flip p xs h f s out)

namespace Scan

def inside (wall : Bool) : Machine :=
  .seq (port 27) (Zone.patchWalk wall) (checkPair wall)
def test (wall : Bool) := Zone.dispatch wall (inside wall)
def time (wall : Bool) (n : ℕ) :=
  Zone.fee wall + 1 + (Zone.patchWalkFee wall n + 1 + cost wall + 1)
def rate (wall : Bool) := time wall 0
theorem linear (wall : Bool) (n : ℕ) : time wall n ≤ rate wall * (1+n) := by
  unfold rate time Zone.patchWalkFee
  rw [Nat.mul_one]
  nlinarith

end Scan

open Zone

theorem Work.test_runs {state : State} {frame : Heap} {q : Exact.Query}
    (wall : Bool) (load : Loaded state frame q w.lo w.hi)
    (split : Split state.heap w.o frame) (live : PinnedLane w.data frame b)
    (inc : CertRefine.Seed.Contains w.ext frame) :
    ∀ᶠ τ in levels, ∀ (a : Slab τ (frontSource w.post))
      (z : SiteEnd ((painted τ J G).side (!b)).toFinset
        ((painted τ I K).side b).toFinset (w.x.family τ b)),
      (if wall then q.c.eval τ = z.point else Exact.Intersection q τ z.point) →
      z.point.1 ∈ Set.Icc a.w.faces.p.point.1 a.w.faces.q.point.1 →
      let U := ((painted τ J G).side b).toFinset
      let F := w.x.family τ b
      ∃ y, (Scan.test wall).Runs state y (Scan.rate wall * (1+xs.length)) state.size ∧
        y.heap = state.heap ∧ Inversion y z.point U ∧
        ∀ upd : Updated U (discretize U F) F z,
          upd.current.inversions = (if bankRegs y 14 = .nil then 1 else 0) := by
  have sub := included split.eq split.sep
  obtain ⟨⟨pre,post,cut⟩,links⟩ := w.slice inc
  filter_upwards [Exact.slice_signs wall q (w.lo :: (w.vs ++ [w.hi]))] with τ signs
  intro a z geo rng U F
  have left := signs.1 w.lo (by simp)
  have right := signs.1 w.hi (by simp)
  have bit {y : State} (inv : Inversion y z.point U) :=
    station_bit inv (a.fr.domain _ rng).2 (fun k m => (a.fr.cuts k m).shrink Set.Subset.rfl a.fr.shrink)
  by_cases wing : Outside w.lo w.hi τ z.point
  · have off : z.point ∈ upperClosure U := by
      have m := (wing_zero a.fr.edit a.fr.left a.fr.right z wing).1
      rw [discretize_exact] at m
      exact (mem_clippedRegion.mp m).1
    obtain ⟨y,k,run,_,inv,hp,_,_,price⟩ :=
      wing_runs load sub geo left right wing off (inner:=Scan.inside wall)
    have fee : k ≤ Scan.time wall xs.length := by unfold Scan.time; omega
    exact ⟨y,run.mono (fee.trans (Scan.linear ..)) le_rfl,hp,inv,bit inv⟩
  obtain ⟨v,go,keep,off⟩ := classify_runs load sub geo left right
  have eq : v.reg (port 14) = v.reg (high 15) := by
    rw [show v.reg (high 15) = .nil from (congrFun keep.bank 15).trans load.zero]
    exact not_ne_iff.mp (mt off.mp wing)
  have again : Loaded v frame q w.lo w.hi :=
    ⟨(congrFun keep.bank _).trans load.west,(congrFun keep.bank _).trans load.east,
      (congrFun keep.bank _).trans load.zero,load.left,load.right,Exact.Query.keep load.args keep.bank,
      load.ready⟩
  obtain ⟨m,l,r,walk,hp,pair,adj,lo,hi⟩ := patchWalk_runs again (by rw [keep.heap];exact sub)
    geo wing live cut links signs.1
  obtain ⟨ml,mr,edge⟩ := w.slice_edge (a.chains b) adj
  obtain ⟨y,last,mem,sign⟩ := Scan.pair_runs wall pair.west pair.east pair.left pair.right
    pair.args pair.ready (by rw [hp,keep.heap]; exact sub)
  have inv := Scan.inversion geo (signs.2 l ml r mr) edge lo hi sign
  have branch := ifEq_true (Q:=saveSign.toRoutine (port 27)) eq
    (Routine.seq_runs (port 27) walk last)
  have size : v.size = state.size := congrArg (fun g : Heap => g.keys.card) keep.heap
  have call := Routine.seq_runs (port 27) go branch
  rw [w.patch_length] at call
  exact ⟨_,call.mono (Scan.linear ..) (max_le le_rfl (max_le size.le
    (max_le size.le (walk.output_size.trans size.le)))),mem.trans (hp.trans keep.heap),inv,bit inv⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
