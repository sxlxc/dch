module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLedger
import Mathlib.Tactic

/-! Recover an origin bound from the interval in the old spine retiled by an opening. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open DCH.Merger.Physical BridgeCode MergerCharges GuardIndex
open Refine (RecordsSelections)
variable {tab' : CandidateTable T} {x finalX : Data} {sd : Bool} {j₀ : Refine.Job T S R}
  {base : Heap} {o : Forward.Memory} {ys rows : List SiteData} {k n : ℕ}

/-- An interval cut out of at most n cells of the old spine. -/
def Foot (c : SpineCore.Columns) (x : Data) (n : ℕ) (l r : ℝ) :=
  ∃ zs : List SiteData, zs.length ≤ n ∧ zs ⊆ spine x ∧ SpineCore.Interval c l r zs

variable {c : SpineCore.Columns} {l₀ r₀ m₀ : ℝ} {A : Inputs}

theorem Foot.append (lo : Foot c x k l₀ m₀) (hi : Foot c x n m₀ r₀) :
    Foot c x (k+n) l₀ r₀ := by
  obtain ⟨as,h₁,s₁,i₁⟩ := lo
  obtain ⟨bs,h₂,s₂,i₂⟩ := hi
  exact ⟨as ++ bs,by rw [List.length_append];exact Nat.add_le_add h₁ h₂,
    List.append_subset.mpr ⟨s₁,s₂⟩,Sequence.glue i₁ i₂⟩

theorem Foot.cell {z : SiteData} (mz : z ∈ spine x) (left : c.lo z = l₀) (right : c.hi z = r₀) :
    Foot c x 1 l₀ r₀ := by
  subst r₀
  exact ⟨[z],le_rfl,by simpa using mz,.step left .done⟩

private theorem establish_at {e : SiteEnd S V H} {d : BoundRec} {side : Bool}
    (match_ : d.matches τ side e) (kind : d.kind = .established) :
    d.vertex.eval τ = e.point := by
  cases e with
  | equality => exact Kind.noConfusion (kind.symm.trans match_.1)
  | selected => exact match_.2.1

theorem Foot.cover (foot : Foot c x n l₀ r₀) (model : Cross.Model τ A I x c) :
    ∃ zs : List SiteData, zs.length ≤ n ∧
    ∀ q ∈ marks τ x, q.1 ∈ Set.Ioo l₀ r₀ → q ∈ Second.marked τ zs := by
  obtain ⟨zs,len,sub,it⟩ := foot
  refine ⟨zs,len,?_⟩
  intro q mq pos
  obtain ⟨z,mz,d,md,k,eq⟩ := Selection.marked_iff.mp mq
  obtain ⟨mb,own⟩ := List.mem_filter.mp mz
  have mem : z ∈ spine x := by
    have inc (i : Bool) : History.plain x i ⊆ spine x := by
      rw [←model.shape.streams]
      exact fun _ m => (List.mem_filter.mp m).1
    rcases List.mem_append.mp mb with l|r
    · exact inc false (List.mem_filter.mpr ⟨(x.serial_perm false).mem_iff.mpr l,own⟩)
    exact inc true (List.mem_filter.mpr ⟨(x.serial_perm true).mem_iff.mpr r,own⟩)
  have mid : z ∈ zs := by
    by_contra off
    obtain ⟨pre,post,cut⟩ := it.contiguous model.shape.order sub
    have far : z ∈ pre ++ post := by
      rw [cut] at mem
      simpa only [List.mem_append,off,false_or] using mem
    have m : z ∈ History.plain x z.polarity := by rw [←model.shape.streams];simp [mem]
    obtain ⟨lo,hi,low,high⟩ := SpineCore.Init.Pin.matches_of_mem model.cert model.pad.legal m
    have aux := model.shape.bounds (!z.polarity)
    rw [Bool.not_not] at aux
    obtain ⟨l,r⟩ := aux z m lo hi low high
    have width := (model.shape.order.width z mem).le
    have between : c.lo z ≤ q.1 ∧ q.1 ≤ c.hi z := by
      rcases List.mem_cons.mp md with rfl|tail
      · rw [←eq,establish_at low k,←l]
        exact ⟨le_rfl,width⟩
      obtain rfl := List.mem_singleton.mp tail
      rw [←eq,establish_at high k,←r]
      exact ⟨width,le_rfl⟩
    exact (it.exterior (pos.1.trans pos.2) model.shape.order cut far).elim
      (fun le => pos.1.not_ge (between.2.trans le)) (fun le => pos.2.not_ge (le.trans between.1))
  exact Selection.marked_iff.mpr ⟨z,mid,d,md,k,eq⟩

theorem Foot.charge (foot : Foot c job.x n l₀ r₀)
    (count : n ≤ 28) (model : Cross.Model τ (painted τ I K) I job.x c)
    (step : PaintedStep first) {time : ℕ} (out : Solved x sd τ j₀ k o ys time tab' base)
    (src : T = ((painted τ J G).side sd).toFinset)
    (tgt : S = ((painted τ J G).side (!sd)).toFinset)
    (left : l₀ ≤ j₀.a.point.1) (right : j₀.d.point.1 ≤ r₀)
    (saved : Second.marked τ ys ⊆ marks τ finalX) :
    TreeBill (archiveReserve [j₀.z]) (archiveReserve ys) time
      (refineRate * (k + 57 * Traversal.available first finalX)) := by
  obtain ⟨rows,len,cover⟩ := foot.cover model
  exact EnclosedSpan.charge out step src tgt (len.trans count)
    (fun v mv pos => cover v mv ⟨left.trans_lt pos.1,pos.2.trans_le right⟩) saved

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
