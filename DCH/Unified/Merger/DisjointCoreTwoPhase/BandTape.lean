module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BandRound
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReleaseTrace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete PerturbCmp
open scoped Classical

variable {S T : Finset Point} {D : Finset Shortcut} {tab : CandidateTable T}
    {x : Data} {side : Bool} {τ : Params} {f g h : Heap} {w : Word}
    {blocks : List (HeldSegment S D tab)} {s : State}

inductive BandTape (f : Heap) (x : Data) (side : Bool) (τ : Params) :
    Heap → Word → List (HeldSegment S D tab) → Prop
  | nil : BandTape f x side τ ∅ .nil []
  | cons {h w next bs block j} (tail : BandTape f x side τ h next bs)
      (data : BandJob.Valid j f x side τ block) (fresh : j.addr ∉ h) :
      BandTape f x side τ (h.insert j.addr (j.packed w next)) (.ptr j.addr) (block::bs)

inductive Pushed (side : Bool) : Heap → Word → Heap → List SiteData → Prop
  | nil {g : Heap} {w : Word} : Pushed side g w g []
  | cons {g h : Heap} {w : Word} {z : SiteData} {zs} (sep : z.storage.Disjoint g)
      (fresh : z.addr ∉ z.storage ∪ g)
      (lo : g.lookup z.lo.addr = some (boundRow z.lo))
      (hi : g.lookup z.hi.addr = some (boundRow z.hi))
      (shape : z = Candidate.header (!side) z.addr z.lo z.hi z.inner z.handle z.splitterPhi z.storage)
      (tree : SplitterFast.fastSplitter.closed z.handle z.entries (SplitterIO.allBoth _) z.splitterPhi z.storage)
      (paths : BracketPaths g z.lo z.hi)
      (tail : Pushed side ((z.storage ∪ g).insert z.addr
        (siteRow z .nil .nil (bracketL z.lo) (bracketR z.hi) w))
        (.ptr z.addr) h zs) : Pushed side g w h (z::zs)

theorem BandJob.Valid.mono {j : BandJob} {block : HeldSegment S D tab}
    (v : j.Valid f x side τ block) (inc : Seed.Contains f g) : j.Valid g x side τ block :=
  {v with facing := v.facing.mono inc, live := v.live.mono inc, lr := inc _ _ v.lr, rr := inc _ _ v.rr}

def capacity (ys : List SiteData) := (ys.map fun z => 2*z.inner.length+3).sum
def buildCost (ys : List SiteData) := (ys.map fun z => (treeRate+17)*(1+z.inner.length)+58).sum

theorem BandTape.loop_runs (tape : BandTape f x side τ h w blocks)
    (part : Split s.heap h g) (inc : Seed.Contains f g) (cur : s.reg (port 0) = w)
    (zero : saved s (arg 9) = .nil) :
    ∃ t ys k, (loop side).Runs s t k (s.size + capacity ys) ∧
      Pushed side g (s.reg (port 1)) t.heap ys ∧ blocks.Forall₂ (CandidateModels side τ) ys ∧
      t.reg (port 0) = .nil ∧ t.reg (port 1) = top ys (s.reg (port 1)) ∧ saved t (arg 9) = .nil ∧
      Preserved s t ∧ k + archiveReserve ys ≤ buildCost ys + 1 := by
  induction tape generalizing s g with
  | nil =>
    have eq : s.heap = g := by rw [part.eq,Finmap.empty_union]
    exact ⟨s,[],1,whileNeq_done (cur.trans zero.symm),by rw [eq];exact .nil,.nil,cur,rfl,zero,fun _ _ => rfl,le_rfl⟩
  | @cons h w next bs block j _ data fresh ih =>
    have off : j.addr ∉ g := part.sep _ (Finmap.mem_insert.mpr (.inl rfl))
    have dis : h.Disjoint g := fun i m => part.sep i (Finmap.mem_insert.mpr (.inr m))
    have sub : Seed.Contains f (h ∪ g) := fun _ _ lk => TieBookWrapper.rightRead dis (inc _ _ lk)
    have hp : s.heap = (h ∪ g).insert j.addr (j.packed w next) := by rw [part.eq,Finmap.insert_union]
    obtain ⟨v,z,k,one,pos,head,nil,heap,sep,new,_,shape,bank,model,cost⟩ :=
      band_round cur hp (by simp [off,fresh]) (data.mono sub)
    obtain ⟨sh,sg⟩ := rows_disjoint_union_right.mp sep
    simp only [Finmap.mem_union,not_or] at new
    have diff : z.addr ∉ z.storage ∪ g := by simp [new.1,new.2.2]
    have more : Split v.heap h ((z.storage ∪ g).insert z.addr
        (siteRow z .nil .nil (bracketL j.lo) (bracketR j.hi) (s.reg (port 1)))) := by
      apply swapSplit
      rw [heap,rows_union_comm dis,← Finmap.union_assoc]
      exact (show Split (z.storage ∪ g ∪ h) (z.storage ∪ g) h from
        ⟨rfl,rows_disjoint_union_left.mpr ⟨sh,rows_disjoint_comm dis⟩⟩).insert new.2.1 _
    obtain ⟨t,ys,m,go,out,models,last,work,zero',save,fee⟩ := ih more (fun _ _ lk =>
      Divide.include_insert diff _ _ _ (TieBookWrapper.rightRead sg (inc _ _ lk))) pos nil
    rw [head] at out work
    have ne : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by rw [cur,← reg_saved,zero];simp
    have cap : capacity (z::ys) = 2*z.inner.length+3+capacity ys := rfl
    have bill : buildCost (z::ys) = (treeRate+17)*(1+z.inner.length)+58+buildCost ys := rfl
    have lo : z.lo = j.lo := congrArg SiteData.lo shape
    have hi : z.hi = j.hi := congrArg SiteData.hi shape
    have tree := model.2.2.2.2.2
    have paths := (data.facing.paths data.left data.right data.width).mono inc
    rw [← lo,← hi] at out paths
    refine ⟨t,z::ys,_,(whileNeq_step ne one go).mono le_rfl
      (by rw [cap];have := one.output_size;omega),.cons sg diff
        (by rw [lo];exact inc _ _ data.lr) (by rw [hi];exact inc _ _ data.rr)
        (by rw [lo,hi];exact shape) tree paths out,.cons model models,last,
      by rw [top_cons,work],zero',bank.trans save,?_⟩
    rw [bill,show archiveReserve (z::ys) = siteReserve z + archiveReserve ys from rfl]
    omega

theorem fuseAll_bands (tape : BandTape f x side τ h (saved s (cell 25)) blocks)
    (part : Split s.heap h f) :
    ∃ t ys k, (fuseAllRoutine side).Runs s t k (s.size + capacity ys) ∧
      Hardware.Audited (fuseAllRoutine side) s t k (s.size + capacity ys) ∧
      Pushed side f .nil t.heap ys ∧ blocks.Forall₂ (CandidateModels side τ) ys ∧
      t.reg (port 1) = front (ys.reverse.map SiteData.addr) ∧ saved t (arg 9) = .nil ∧
      Preserved s t ∧ k + archiveReserve ys ≤ buildCost ys + 9 := by
  obtain ⟨u,one,hp,pos,head,_,nil,bank⟩ := init_runs s
  obtain ⟨t,ys,k,two,out,models,_,work,zero,save,pay⟩ := tape.loop_runs (s:=u)
    (hp.symm ▸ part) (fun _ _ lk => lk) pos nil
  rw [head] at out work
  rw [top_eq] at work
  have go : (fuseAllRoutine side).Runs s t (7+1+k) (s.size + capacity ys) :=
    (Routine.seq_runs (port 27) one two).mono le_rfl (by have := one.output_size;omega)
  exact ⟨t,ys,_,go,Hardware.audited go,out,models,work,zero,bank.trans save,by omega⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
