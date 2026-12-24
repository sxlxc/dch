module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeLoop
public import DCH.Unified.Merger.TwoPhaseEngine.EngineFeeds
import Mathlib.Tactic

/-! Normalize the stationary and edited archives in their own regions before publication. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open CertRefine hiding Program Mem Row
open FingerTree24Mut (Step)
open SplitterFast TwoPhaseEngine Fusion
open DCH.Unified.JoinDelete
open scoped Classical

variable {s t : State} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

open Refine (StackRows)
open SpineCore.Init (ptr)
variable {sta edit : List SiteData}

def batch (i : Fin R_core) : Machine :=
  .seq (port 27) (rCopy (slot i) cursor) (.seq (port 27) (rClear (port 1)) loop)

def both : Machine := .seq (port 27) (batch (cell 31)) (batch (arg 3))

theorem batch_runs {i : Fin R_core}
    (head : saved s i = ptr zs)
    (zero : s.reg (port 0) = .nil) (empty : saved s (arg 9) = .nil)
    (reg : Region s.heap f (zs.flatMap SiteData.ids))
    (stack : StackRows s.heap zs) (clean : ∀ z ∈ zs, Clean s.heap z) :
    ∃ t ys k, (batch i).Runs s t k (s.size + room zs) ∧
      Region t.heap f (ys.flatMap SiteData.ids) ∧ StackRows t.heap ys ∧
      (∀ z ∈ ys, Clean t.heap z) ∧ t.reg (port 0) = .nil ∧ saved t = saved s ∧
      List.Forall₂ Change zs ys ∧ Predecessors t.heap .nil (ys.map SiteData.addr) ∧
      k + archiveReserve ys ≤ archiveReserve zs + unitPrice*zs.length + 5 := by
  let u := s.put cursor (s.reg (slot i))
  have one : (rCopy (slot i) cursor).Runs s u 1 s.size := rCopy_runs ..
  have bank : saved u = Function.update (saved s) (arg 9) (saved s i) := by
    funext j
    by_cases eq : j = arg 9
    · subst j;simp [reg_saved,u,Store.put,cursor]
    simp only [reg_saved,u,Store.put,cursor,Function.update_of_ne eq,
      Function.update_of_ne (slots_ne (Fin.val_ne_of_ne eq))]
  let v := u.put (port 1) .nil
  have prev : v.reg (port 1) = .nil := by simp [v,Store.put]
  have saved_eq : saved v = saved u := by
    funext j
    simp [v,reg_saved,Store.put,apart]
  obtain ⟨t,ys,k,run⟩ := loop_runs (s:=v)
    (by rw [saved_eq,bank,Function.update_self];exact head)
    (by simpa +decide [v,u,Store.put,cursor,Fusion.separate] using zero) reg stack clean
  refine ⟨_,_,_,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) (rClear_runs u (port 1)) run.run)).mono le_rfl
    (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl)),run.reg,run.rows,run.clean,run.zero,?_,run.chain,by rw [←prev];exact run.prev,?_⟩
  · rw [run.bank,saved_eq,bank,Function.update_idem,←empty,Function.update_eq_self]
  have := run.cost
  omega

theorem strip (r : Region h f (zs.flatMap SiteData.ids)) (clean : ∀ z ∈ zs, Clean h z) :
    ∃ g, Split h g f ∧ g.keys = (zs.flatMap SiteData.ids).toFinset ∧ ∀ z ∈ zs, Clean g z := by
  obtain ⟨g,sp,keys⟩ := r.split
  refine ⟨_,sp,keys,fun z m => (clean _ m).move ?_⟩
  intro i hi
  have mem : i ∈ g := by rw [←Finmap.mem_keys,keys,List.mem_toFinset];exact member m i hi
  rw [sp.eq,Finmap.lookup_union_left mem]

structure Feeds (s t : State) (g f : Heap) (sta edit xs ys : List SiteData) (k : ℕ) : Prop where
  run : both.Runs s t k (s.size + room sta + room edit)
  saved_eq : saved t = saved s
  left : Publish.Retained t g f xs
  right : ClosedFeed g t ys
  sta_change : List.Forall₂ Change sta xs
  edit_change : List.Forall₂ Change edit ys
  sta_prev : Predecessors t.heap .nil (xs.map SiteData.addr)
  edit_prev : Predecessors t.heap .nil (ys.map SiteData.addr)
  cost : k + archiveReserve xs + archiveReserve ys ≤
    archiveReserve sta + archiveReserve edit + unitPrice*(sta.length + edit.length) + 11

theorem both_runs (kept : Publish.Retained s g f sta)
    (closed : ClosedFeed g s edit) : ∃ t h xs ys k, Feeds s t h f sta edit xs ys k := by
  obtain ⟨b,sp,nd,keys,clean,_⟩ := kept.combine closed
  have reg := Region.of_split sp keys nd
  rw [List.flatMap_append] at reg
  obtain ⟨mid,l,r⟩ := reg.partition
  have a (z) (m : z ∈ sta ++ edit) : Clean s.heap z :=
    (clean _ m).mono (fun _ _ lk => sp.read lk)
  obtain ⟨u,xs,j,one,gx,rows,ok,nil,bank,sta_change,prev₁,bill⟩ :=
    batch_runs kept.head closed.cursor closed.empty l kept.stack
      (fun _ m => a _ (List.mem_append_left _ m))
  obtain ⟨line,good⟩ := through l gx r closed.stack (fun _ m => a _ (List.mem_append_right _ m))
  obtain ⟨h,re,rs⟩ := (gx.compose r).move.partition
  obtain ⟨t,ys,k,two,gy,rows',ok',nil',bank',edit_change,prev₂,bill'⟩ :=
    batch_runs (i:=arg 3) (s:=u) (by rw [bank];exact closed.head)
      nil (by rw [bank];exact closed.empty) re line good
  obtain ⟨ln,cl⟩ := through re gy rs rows ok
  have eq := bank'.trans bank
  obtain ⟨bs,part,ks⟩ := rs.split
  refine ⟨t,h,xs,ys,_,(Routine.seq_runs (port 27) one two).mono le_rfl ?_,eq,
    ⟨?_,ln,rs.unique,bs,part,ks,?_⟩,
    ⟨nil',by rw [eq];exact closed.empty,?_,rows',gy.unique,strip gy ok'⟩,sta_change,edit_change,?_,prev₂,?_⟩
  · have := one.output_size
    omega
  · rw [eq,ptr,addresses sta_change]
    exact kept.head
  · intro z m
    apply (cl _ m).move
    intro i hi
    have mem : i ∈ bs := by rw [←Finmap.mem_keys,ks,List.mem_toFinset];exact member m i hi
    apply Eq.trans _ (Refine.projected gy _ ((rs.domain i).mpr (.inl (member m i hi))))
    rw [part.eq,Finmap.lookup_union_left mem]
  · rw [eq,addresses edit_change]
    exact closed.head
  · apply prev₁.transfer
    intro i mi r lk
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mi
    have mem := (rs.domain z.addr).mpr (.inl (member mz _ List.mem_cons_self))
    exact ⟨_,(Refine.projected gy _ mem).symm.trans ((Refine.projected re _ mem).trans lk),rfl⟩
  rw [Nat.mul_add]
  omega

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
