module
public import DCH.Unified.Merger.SpineFront.GuardedEdit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Extract CutList ArchivePath
variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s : Full} {D : Directory}

theorem agree_base {w : Word} {E : Directory} {ids js : List ℕ}
    (a : Packet10 D f w xs ids) (c : Packet10 E f w xs js) : ∀ p ∈ xs, D.base p = E.base p := by
  induction xs generalizing w ids js with
  | nil => simp
  | cons q qs ih =>
    cases ids with
    | nil => exact False.elim a
    | cons i ids =>
      cases js with
      | nil => exact False.elim c
      | cons j js =>
        obtain ⟨rfl,row,read,ptr,tail⟩ := a
        obtain ⟨eq,row',read',ptr',tail'⟩ := c
        cases Word.ptr.inj eq
        cases Option.some.inj (read.symm.trans read')
        intro p mp
        rcases List.mem_cons.mp mp with rfl|m
        · exact Word.ptr.inj (ptr.symm.trans ptr')
        exact ih tail tail' p m

theorem guardedEdit_runs_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuardsAt x root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (main 2) = .ptr (u p))
    (top : s.reg (main 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (main 1)) flip xs) :
    ∃ t owned ext data a lo hi rows l r u' vs,
      (guardedEditRoutine flip).Runs s t (guardTime flip xs)
        (C_spine * volume I + 4 * (1 + xs.length) + f.keys.card) ∧
      GuardedEdit root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs ∧
      guardTime flip xs + archiveReserve (remainder x (rows.map Prod.snd)) +
        archiveReserve (rows.map Prod.snd) ≤ x.reserve + guardCost * (1 + xs.length) := by
  cases flip
  · obtain ⟨t,mid,m,owned,ext,before,patch,g,data,a,lo,hi,rows,l,r,vs,idx,e,u',
      run,post,drop,dis,cells,eq,pins,part,sep,fresh,bases,ready,model,ends,names,sv,hd,kept,queue,live,
      report,sz,res,expiry⟩ := slabSpliceAndPin_runs_at at_ edit guards sp ptr top dir pkt
    refine ⟨t,owned,ext,data,a,lo,hi,rows,l,r,u',vs,run.mono le_rfl (by omega),
      ⟨⟨mid,before,post,?_⟩,part,sep,pins,model,names,sv,hd,kept,queue,live,sz,res,expiry,report,?_⟩,?_⟩
    · rw [guardChange,ite_eq_right (by decide),(post.plan edit).side]
      exact ⟨_,_,_,_,_,drop,dis,cells,eq,fresh,ready,ends⟩
    · intro _ E input v m i mi
      obtain ⟨_,one,_⟩ := pkt rfl
      obtain ⟨_,two,_⟩ := input rfl
      refine (bases v m i mi).trans (agree_base one two _ ?_)
      have pts := List.mem_map_of_mem (f:=Loc.point) m
      rw [ready.points,packet] at pts
      obtain ⟨q,mq,heq⟩ := List.mem_map.mp pts
      rw [←heq];exact mq
    change guardWork xs + _ + _ ≤ _
    rw [res];exact Nat.add_le_add_left (guard_bound false xs) _
  obtain ⟨mid,owned,before,a,lo,hi,rows,l,r,run,post,cand,_⟩ :=
    spineSlab_runs_at (s:=core s) at_ edit sp ptr top dir pkt
  let extra := s.extra (R:=140) (K:=R_win)
  have first := spineSlabRoutine.bank_runs extra run
  rw [show (core s).extend extra = s from Store.extend_base _] at first
  obtain ⟨t,g,data,l₀,c,n,dst,go,part,sep,eq,rd,drop,size,model,names,sv,hd,kept,report⟩ :=
    post.flip_run (v:=mid.extend extra) (Store.base_extend ..) edit cand
  have pins : SurvivingCutPins data g := by
    rw [eq]
    refine (guards post model (by exact (post.plan edit).lower rfl) ⟨[lowerLoc a.pivot],rfl⟩).pins ?_ ?_
    · intro d v mv
      obtain ⟨_,_,_,basis,_⟩ := post.input
      have old : v ∈ x.all ∨ v = single x a lo hi := by
        by_cases e : d = b
        · subst d
          obtain ⟨_,_,span,now⟩ := model.span
          by_cases eq : v = single x a lo hi
          · exact .inr eq
          apply Or.inl
          apply inAll (b:=b)
          simp [now] at mv
          simp [span]
          tauto
        have e' : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
        rw [e',model.other] at mv
        exact .inl (inAll mv)
      have cache : LiveCache (lowered before x a lo hi l₀ c n) v := by
        rcases old with old | rfl
        · exact post.flip_cache rd old
        exact post.flip_cache rd (v:=a.pivot) (inAll (anchor_lane post.near (by simp)))
      obtain ⟨row,rd',ptr'⟩ := cache
      have key : v.cache ∈ laneIds x := by
        rcases old with old | rfl
        · exact TaggedLane.cache_key old
        exact TaggedLane.cache_key (v:=a.pivot) (inAll (anchor_lane post.near (by simp)))
      have nd := List.nodup_cons.mp basis.graph.unique
      have preserve := drop.same (lane_away basis.graph _ key).1 (fun m =>
        (List.nodup_append.mp (List.nodup_append.mp nd.2).1).2.2 _ key _ m rfl)
      obtain ⟨_,read,_,_,back,_⟩ := retarget_read (preserve.trans rd') lo a.pivot hi
        (westGuard lo hi [single x a lo hi]) (eastGuard lo hi [single x a lo hi])
      exact ⟨_,read,back.trans ptr'⟩
    intro d q mq v w pin
    obtain ⟨z,mz,addr,left,right⟩ := model.cuts d q mq
    obtain ⟨_,_,_,live,_⟩ := post.input
    have old := (retained_mem.mp mz).1
    have keep {i} (m : i ∈ z.ids) : (lowered before x a lo hi l₀ c n).lookup i = before.lookup i :=
      post.flip_preserves rd (List.mem_flatMap.mpr ⟨_,Cut.both old,m⟩)
    have equal {i} (m : i ∈ z.ids) : (repaired (lowered before x a lo hi l₀ c n)
        lo a.pivot hi [single x a lo hi]).lookup i =
        (repaired before lo a.pivot hi [single x a lo hi]).lookup i :=
      poke_same (poke_same (keep m) _ _ _) _ _ _
    obtain ⟨⟨l,r⟩,_,lk,rest⟩ := pin
    have row : PinnedRow (repaired (lowered before x a lo hi l₀ c n) lo a.pivot hi [single x a lo hi]) q v w :=
      ⟨⟨(equal (by rw [left];simp [Cut.ids])).trans l,(equal (by rw [right];simp [Cut.ids])).trans r⟩,
        _,(equal (by rw [addr];simp [Cut.ids])).trans lk,rest⟩
    obtain ⟨v₀,w₀,_,_,read,wl,wr⟩ := post.exterior.cuts d z old
    obtain ⟨defs,head,hd,l0,r1⟩ := post.definitions old
    have same := Option.some.inj (read.symm.trans hd)
    have orig : PinnedRow (lowered before x a lo hi l₀ c n) z v₀ w₀ :=
      ⟨⟨(keep (by simp [Cut.ids])).trans defs.1,(keep (by simp [Cut.ids])).trans defs.2⟩,
        head,(keep List.mem_cons_self).trans hd,l0,r1,same ▸ wl,same ▸ wr⟩
    have off (i) (m : i ∈ [z.left.cache,z.right.cache]) {j : Loc} (mem : j ∈ [lo,a.pivot,hi]) :
        guardTarget a.pivot j ≠ some i := by
      intro hit
      obtain ⟨_,get,_,val⟩ := post.cut_access (anchor_lane post.near mem) (guardTarget_eq_some.mp hit).2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact Cut.no_ptr ((congrFun (Option.some.inj (defs.1.symm.trans get)) 0).trans val)
      exact Cut.no_ptr ((congrFun (Option.some.inj (defs.2.symm.trans get)) 0).trans val)
    unfold PinnedRow Definitions at row ⊢
    rw [addr,left,right] at row ⊢
    exact drop.retarget_pins live.graph mz lo a.pivot hi
      (westGuard lo hi [single x a lo hi]) (eastGuard lo hi [single x a lo hi])
      (fun i m => ⟨off i m (by simp),off i m (by simp)⟩) orig row
  obtain ⟨_,_,div⟩ := post.detached
  have read (i) (m : i ∈ (rows.map Prod.snd).flatMap SiteData.ids) :
      t.heap.lookup i = owned.lookup i := by
    rw [part.eq,Finmap.lookup_union_left (show i ∈ owned by
      rw [←Finmap.mem_keys,div.keys];exact List.mem_toFinset.mpr m)]
  have same : mid.size = s.size := by
    change (low mid).heap.keys.card = s.heap.keys.card
    rw [post.split.size,rows_union_card post.disjoint,←Nat.add_assoc,
      ←rows_union_card (rows_disjoint_union_right.mp post.split.sep).1,post.domain,sp.size]
  have credit : guardTime true xs + archiveReserve (remainder x (rows.map Prod.snd)) +
      archiveReserve (rows.map Prod.snd) = x.reserve + guardTime true xs := by
    rw [Nat.add_assoc,div.reserve,Nat.add_comm]
  refine ⟨t,owned,g,data,a,lo,hi,rows,l,r,u,_,(Routine.seq_runs (main 19) first go).mono le_rfl ?_,
    ⟨⟨mid,before,post,?_⟩,part,sep,pins,model,names,sv,hd,kept,
      Cursor.moveRows div.queue (fun i m => read _ ((Cursor.subkeys _).subset m)),
      fun z m => RetireQueue.move_closed (div.closed z m) fun i n => read _ (List.mem_flatMap.mpr
        ⟨_,m,n⟩),?_,credit,(post.decision edit).2,report,fun e => by contradiction⟩,by rw [credit];exact Nat.add_le_add_left (guard_bound true xs) _⟩
  · have bound : s.size ≤ C_spine * volume I + f.keys.card := by
      rw [Store.size,sp.size];exact Nat.add_le_add_right at_.live_space _
    change max s.size mid.size ≤ _
    omega
  · rw [guardChange,ite_eq_left rfl,(post.plan edit).side]
    exact ⟨_,_,_,_,rd,rfl,drop,eq⟩
  simpa using size.trans same

theorem guardedEdit_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuards root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (main 2) = .ptr (u p))
    (top : s.reg (main 31) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (main 1)) flip xs) :
    ∃ t owned ext x data a lo hi rows l r u' vs,
      (guardedEditRoutine flip).Runs s t (guardTime flip xs)
        (C_spine * volume I + 4 * (1 + xs.length) + f.keys.card) ∧
      GuardedEdit root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs ∧
      guardTime flip xs + archiveReserve (remainder x (rows.map Prod.snd)) +
        archiveReserve (rows.map Prod.snd) ≤ x.reserve + guardCost * (1 + xs.length) := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,owned,ext,rest⟩ := guardedEdit_runs_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit (guards.on x) sp ptr top dir pkt
  exact ⟨t,owned,ext,x,rest⟩

end DCH.Unified.Merger.SpineFront
