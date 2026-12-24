module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Loop
public import DCH.Unified.Merger.TwoPhaseEngine.MarkedStage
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

open Second Second.Pinned
open Decode (boundaryIds)
variable {g : Heap}

theorem pins_for_header {z : SiteData} {j : BandJob}
    (lo : z.lo = j.lo) (hi : z.hi = j.hi) (owner : z.owner = none) :
    (pinsFor j).Perm (descriptors z) := by
  rw [pinsFor,descriptors,lo,hi,owner]
  apply List.perm_iff_count.mpr
  intro i
  simp only [boundaryIds,List.count_append,List.count_cons,List.count_nil]
  simp
  omega

theorem fuse_loop (tape : Packed f x side τ h w blocks pins)
    (part : Split s.heap h g) (inc : Seed.Contains f g) (cur : s.reg (port 0) = w)
    (zero : saved s (arg 9) = .nil) :
    ∃ t ys k, (Fusion.loop side).Runs s t k (s.size + capacity ys) ∧
      Pushed side g (s.reg (port 1)) t.heap ys ∧ blocks.Forall₂ (CandidateModels side τ) ys ∧
      t.reg (port 0) = .nil ∧ t.reg (port 1) = top ys (s.reg (port 1)) ∧ saved t (arg 9) = .nil ∧
      Preserved s t ∧ Endpoints x side ys ∧ Located f (x.lane (!side)) (x.lane side) ys ∧
      FullLines x side ys ∧ pins.Perm (ys.flatMap descriptors) ∧ k + archiveReserve ys ≤ buildCost ys + 1 := by
  induction tape generalizing s g with
  | nil =>
    have eq : s.heap = g := by rw [part.eq,Finmap.empty_union]
    exact ⟨s,[],1,whileNeq_done (cur.trans zero.symm),by rw [eq];exact .nil,.nil,cur,rfl,zero,fun _ _ => rfl,by simp [Second.Endpoints],by simp [Pinned.Located],by simp [FullLines],.nil,le_rfl⟩
  | @cons h w next bs block j pins _ data fresh ih =>
    have off : j.addr ∉ g := part.sep _ (Finmap.mem_insert.mpr (.inl rfl))
    have dis : h.Disjoint g := fun i m => part.sep i (Finmap.mem_insert.mpr (.inr m))
    have sub : Seed.Contains f (h ∪ g) := fun _ _ lk => TieBookWrapper.rightRead dis (inc _ _ lk)
    have hp : s.heap = (h ∪ g).insert j.addr (j.packed w next) := by rw [part.eq,Finmap.insert_union]
    obtain ⟨v,z,k,one,pos,head,nil,heap,sep,new,_,shape,bank,model,subset,cost⟩ :=
      Pinned.band_round cur hp (by simp [off,fresh]) (data.toReady.mono sub)
    obtain ⟨sh,sg⟩ := rows_disjoint_union_right.mp sep
    simp only [Finmap.mem_union,not_or] at new
    have diff : z.addr ∉ z.storage ∪ g := by simp [new.1,new.2.2]
    have more : Split v.heap h ((z.storage ∪ g).insert z.addr
        (siteRow z .nil .nil (bracketL j.lo) (bracketR j.hi) (s.reg (port 1)))) := by
      apply swapSplit
      rw [heap,rows_union_comm dis,← Finmap.union_assoc]
      exact (show Split (z.storage ∪ g ∪ h) (z.storage ∪ g) h from
        ⟨rfl,rows_disjoint_union_left.mpr ⟨sh,rows_disjoint_comm dis⟩⟩).insert new.2.1 _
    obtain ⟨t,ys,m,go,out,models,last,work,zero',save,tailEnds,found,full,perm,fee⟩ := ih more (fun _ _ lk =>
      Divide.include_insert diff _ _ _ (TieBookWrapper.rightRead sg (inc _ _ lk))) pos nil
    rw [head] at out work
    have ne : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by rw [cur,← reg_saved,zero];simp
    have cap : capacity (z::ys) = 2*z.inner.length+3+capacity ys := rfl
    have bill : buildCost (z::ys) = (treeRate+17)*(1+z.inner.length)+58+buildCost ys := rfl
    have lo : z.lo = j.lo := congrArg SiteData.lo shape
    have hi : z.hi = j.hi := congrArg SiteData.hi shape
    have tree := model.2.2.2.2.2
    have paths := (data.paths).mono inc
    rw [← lo,← hi] at out paths
    refine ⟨t,z::ys,_,(whileNeq_step ne one go).mono le_rfl
      (by rw [cap];have := one.output_size;omega),.cons sg diff
        (by rw [lo];exact inc _ _ data.lr) (by rw [hi];exact inc _ _ data.rr)
        (by rw [lo,hi];exact shape) tree paths out,.cons model models,last,
      by rw [top_cons,work],zero',bank.trans save,?_,?_,?_,?_,?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl|m
      · rw [lo,hi];exact ⟨data.lo,data.hi⟩
      exact tailEnds y m
    · intro y mem
      rcases List.mem_cons.mp mem with rfl|m
      · refine ⟨subset,?_⟩
        rw [lo,hi]
        refine ⟨data.exits,?_⟩
        exact fun l m => m.elim (fun p => (data.west l p).1) (fun p => (data.east l p).1)
      exact found y m
    · intro y m
      rcases List.mem_cons.mp m with rfl|m
      · rw [lo,hi];exact ⟨data.first,data.last⟩
      exact full _ m
    · exact (pins_for_header lo hi (congrArg SiteData.owner shape)).append perm
    rw [bill,show archiveReserve (z::ys) = siteReserve z + archiveReserve ys from rfl]
    omega

theorem fuse_with_ends (tape : Packed f x side τ h (saved s (cell 25)) blocks pins)
    (part : Split s.heap h f) :
    ∃ t ys k, (fuseAllRoutine side).Runs s t k (s.size + capacity ys) ∧
      Hardware.Audited (fuseAllRoutine side) s t k (s.size + capacity ys) ∧
      Pushed side f .nil t.heap ys ∧ blocks.Forall₂ (CandidateModels side τ) ys ∧
      t.reg (port 1) = front (ys.reverse.map SiteData.addr) ∧ saved t (arg 9) = .nil ∧
      Preserved s t ∧ Endpoints x side ys ∧ Located f (x.lane (!side)) (x.lane side) ys ∧
      FullLines x side ys ∧ pins.Perm (ys.flatMap descriptors) ∧ k + archiveReserve ys ≤ buildCost ys + 9 := by
  obtain ⟨u,one,hp,pos,head,_,nil,bank⟩ := Fusion.init_runs s
  obtain ⟨t,ys,k,two,out,models,_,work,zero,save,ends,found,full,perm,pay⟩ := fuse_loop tape (s:=u)
    (hp.symm ▸ part) (fun _ _ lk => lk) pos nil
  rw [head] at out work
  rw [top_eq] at work
  have go : (fuseAllRoutine side).Runs s t (7+1+k) (s.size + capacity ys) :=
    (Routine.seq_runs (port 27) one two).mono le_rfl (by have := one.output_size;omega)
  exact ⟨t,ys,_,go,Hardware.audited go,out,models,work,zero,bank.trans save,ends,found,full,perm,by omega⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
