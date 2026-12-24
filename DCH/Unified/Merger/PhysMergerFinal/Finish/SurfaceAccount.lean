module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceEconomy
import Mathlib.Tactic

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

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

namespace Accounting
open Refine
variable {d : Bool} {z z' : SiteData} {α β : BoundRec} {zs ts : List SiteData}

theorem vertex (a : EndAt x d α) : α.vertex ∈ x.lane d :=
  a.elim (fun h => h.1) (fun h => h.2.1.1)

theorem at_end (one : EndAt job.data d α) (two : EndAt job.data d β)
    (u : g.lookup α.addr = some (boundRow α))
    (v : g.lookup β.addr = some (boundRow β))
    (eq : α.addr = β.addr) :
    α.vertex = β.vertex ∧ α.kind = β.kind := by
  rw [eq] at u
  have same := Option.some.inj (u.symm.trans v)
  refine ⟨List.inj_on_of_nodup_map (job.post.lanes d).unique (vertex one) (vertex two)
    (Word.ptr.inj (congrFun same 4)),?_⟩
  have kind : α.kind.code = β.kind.code := Word.scalar.inj (congrFun same 0)
  revert kind
  generalize α.kind = l
  generalize β.kind = r
  cases l <;> cases r <;> norm_num [Kind.code]

theorem compare (one : Referenced job.data d z) (two : Referenced job.data d z')
    (u : LinkedSite g z) (v : LinkedSite g z') (eq : z.addr = z'.addr) :
    z.lo.vertex = z'.lo.vertex ∧ z.lo.kind = z'.lo.kind ∧
    z.hi.vertex = z'.hi.vertex ∧ z.hi.kind = z'.hi.kind := by
  obtain ⟨_,_,_,_,lk⟩ := u.header
  obtain ⟨_,_,_,_,rd⟩ := v.header
  rw [eq] at lk
  have same := Option.some.inj (lk.symm.trans rd)
  obtain ⟨a,b⟩ := at_end one.lo two.lo u.low v.low (Word.ptr.inj (congrFun same 2))
  exact ⟨a,b,at_end one.hi two.hi u.high v.high (Word.ptr.inj (congrFun same 3))⟩

theorem subset (one : References job.data d zs) (two : References job.data d ts)
    (u : ∀ z ∈ zs, LinkedSite g z) (v : ∀ z ∈ ts, LinkedSite g z)
    (eq : zs.map SiteData.addr = ts.map SiteData.addr) :
    Second.marked τ zs ⊆ Second.marked τ ts := by
  intro p mp
  obtain ⟨z,mz,e,me,tag,pt⟩ := Selection.marked_iff.mp mp
  obtain ⟨w,mw,same⟩ := List.mem_map.mp (eq ▸ List.mem_map_of_mem (f:=SiteData.addr) mz :
    z.addr ∈ ts.map SiteData.addr)
  obtain ⟨l,k,r,j⟩ := compare (one z mz) (two w mw) (u z mz) (v w mw) same.symm
  refine Selection.marked_iff.mpr ⟨w,mw,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at me
  rcases me with rfl | rfl
  · exact ⟨_,List.mem_cons_self,k.symm.trans tag,by rwa [← l]⟩
  exact ⟨w.hi,by simp,j.symm.trans tag,by rwa [←r]⟩

theorem heap {f₁ : First a target elapsed τ}
    (d : Passage f₁ s y events div initial final work) :
    ∀ z ∈ d.result.sta ++ d.result.edit, LinkedSite y.heap z :=
  fun z m => (d.result.published.sites z m).mono (fun _ _ rd => d.result.published.split.read rd)

theorem renew (src : Surface D k q c)
    {f₁ : First a (middle r) elapsed τ}
    (d : Passage f₁ s y events div initial final work) :
    Second.marked τ d.fresh ⊆ Second.marked τ q.pass.fresh := by
  obtain ⟨one,two⟩ := SweepNames.initial_names d src.edit src.clean
  obtain ⟨three,four⟩ := SweepNames.initial_names q.pass src.edit src.clean
  have eq := q.same_feeds d src.edit src.search
  have sta := subset (τ:=τ) one three
    (fun _ m => heap d _ (List.mem_append_left _ m))
    (fun _ m => heap q.pass _ (List.mem_append_left _ m)) (congrFun eq.symm 0)
  have edit := subset (τ:=τ) two four
    (fun _ m => heap d _ (List.mem_append_right _ m))
    (fun _ m => heap q.pass _ (List.mem_append_right _ m)) (congrFun eq.symm 1)
  have perm {as bs : List SiteData} (h : as.Perm bs) : Second.marked τ as = Second.marked τ bs := by
    ext p
    simp only [Selection.marked_iff,h.mem_iff]
  rw [Passage.fresh,Passage.fresh,Selection.appended,Selection.appended,
    perm d.result.weave.1.perm,perm q.pass.result.weave.1.perm,
    Selection.appended,Selection.appended]
  exact Finset.union_subset_union (Finset.union_subset_union sta edit) (Finset.Subset.refl _)

end Accounting
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
