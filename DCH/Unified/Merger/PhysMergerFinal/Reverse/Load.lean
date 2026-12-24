module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Fuse
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Assemble
public import DCH.Unified.Merger.TwoPhaseEngine.RetainedFeed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open FingerTree24Mut (Step)
open Second.Direction (Keeps bit)
variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {blocks old : List (HeldSegment S D tab)} {x : Data} {side : Bool} {τ : Params}
    {d f h base : Heap} {s t : State} {bs : List (SiteBand S T H)}
    {w : Word} {zs prior : List SiteData} {pins : List ℕ}

open Second

def combine (side : Bool) : Machine := .seq (port 27) routine (fuseAllRoutine side)
def load (b : Bool) : Machine :=
  .seq (port 27) (combine (!b)) ((loadCandidates (!b)).toRoutine (port 27))

structure Loaded (x : Data) (b : Bool) (τ : Params) (base : Heap) (zs : List SiteData)
    (blocks : List (HeldSegment S D tab)) (t : State) (ys : List SiteData) : Prop where
  head : t.reg (port 0) = front (ys.reverse.map SiteData.addr)
  clear : saved t (arg 3) = .nil
  zero : saved t (arg 9) = .nil
  retained : ∃ g, Kept base g (saved t (cell 31)) zs.reverse ∧ Pushed (!b) g .nil t.heap ys ∧
    Pinned.Located g (x.lane b) (x.lane (!b)) ys
  flags : ∀ z ∈ ys.reverse, ReverseTree (!b) t.heap z ∧ saved t (arg 1) = z.flags ∧
    saved t (arg 4) = {z with closed := false}.flags
  worklist : Worklist t.heap ys.reverse
  models : blocks.Forall₂ (CandidateModels (!b) τ) ys
  clean : ∀ z ∈ zs.reverse, Clean t.heap z
  domain : ∀ i, i ∈ t.heap ↔ i ∈ base ∨ i ∈ zs.map SiteData.addr ∨ i ∈ owned ys
  ends : Second.Endpoints x (!b) ys
  lines : FullLines x (!b) ys

variable {raw : List (SiteBand S T H)} {ys : List SiteData} {b : Bool} {g : Heap}

theorem load_runs {rel : _ → SiteData → Prop}
    (stack : Stack (fun j band => Rooted j base x (!b) τ band)
      base rel s.heap (saved s (arg 3)) raw.reverse zs blocks.reverse pins)
    (zero : saved s (arg 9) = .nil) (empty : saved s (cell 31) = .nil) :
    ∃ t ys k, (Reverse.load b).Runs s t k (s.size + capacity ys) ∧
      Loaded x b τ base zs blocks t ys ∧ pins.Perm (ys.reverse.flatMap descriptors) ∧
      bit t = Direction.first (interiorBands raw) (bit s) ∧ Keeps s t ∧
      k + archiveReserve ys ≤ 397*raw.length + buildCost ys + 29 := by
  obtain ⟨v,g,d,one,_,split,tape,ret,_,fixed,flag⟩ := pack_all stack zero empty
  rw [List.reverse_reverse] at tape flag
  obtain ⟨t,ys,k,two,_,out,models,head,nil',save,ends,found,full,perm,pay⟩ := fuse_with_ends tape split
  have first : (combine (!b)).Runs s t _ (s.size + capacity ys) :=
    (Routine.seq_runs (port 27) one two).mono le_rfl (by have := one.output_size;omega)
  have run := (Routine.seq_runs (port 27) first (loadCandidates_runs (!b) t)).mono le_rfl
    (max_le le_rfl first.output_size)
  obtain ⟨pos,blank,zro,rows,flags⟩ := out.phaseTwo head nil'
  have packed := (save.trans (preserved_candidates (!b) t)) (cell 31) (by unfold Protected;decide)
  have dir := (save.trans (preserved_candidates (!b) t)) (cell 32) (by unfold Protected;decide)
  have same : bit (candidates (!b) t) = bit v := by rw [bit,bit,dir]
  rw [←packed] at ret
  refine ⟨candidates (!b) t,ys,_,run,
    ⟨pos,blank,zro,⟨g,ret,out,by simpa using found⟩,flags,rows,models,
    fun z m => (ret.rows.2.2 z m).mono out.contains,?_,ends,full⟩,
    perm.trans ((List.reverse_perm ys).symm.flatMap_right _),same.trans flag,
    fixed.trans (.of_preserved (save.trans (preserved_candidates (!b) t))),?_⟩
  · intro i
    change i ∈ t.heap ↔ _
    rw [out.domain,ret.region.domain,List.map_reverse,List.mem_reverse]
    tauto
  rw [List.length_reverse]
  omega

theorem Loaded.layout (built : Loaded x b τ base zs blocks t ys)
    (reg : Region base f (zs.reverse.flatMap payloadRows ++ ys.reverse.flatMap descriptors)) :
    ∃ frame, Region frame f (zs.reverse.flatMap SiteData.ids) ∧
      Refine.Layout frame t (jobs blocks ys) [] := by
  obtain ⟨g,held,out,_⟩ := built.retained
  obtain ⟨frame,first,rest⟩ := (held.layout reg).move.partition
  have live : Region t.heap frame (ys.reverse.flatMap SiteData.ids) := by
    simpa using Region.build (xs:=[]) out (by simpa using first)
  refine ⟨frame,rest,?_⟩
  simp only [Refine.Layout,Refine.footprint,(jobs_sites built.models).1,List.append_nil]
  exact ⟨live.split,live.unique,by simp,built.worklist,built.head,built.zero,built.clear,by
    simp [Refine.StackRows]⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
