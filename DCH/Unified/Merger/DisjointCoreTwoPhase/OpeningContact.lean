module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.OpenWalk
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingStream
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule Dispatch DisjointCoreBack.LocalSearch
open scoped Classical

/-- Static search data for a crossing at the initial head. All lookups and
ticket fields are in the state before preparation and detachment. -/
structure OpeningContact (s : State) (z : SiteData) (b : Bool) (c : Contact) (v : Loc)
    (phy : Heap) (pool : Finset Point) (es : Entries) : Prop where
  data : Discovery (Walk.aimed s z b) s.heap z b c v
  sub : Seed.Contains phy s.heap
  protectedRows : ∀ i ∈ phy, Outside i z b c ∧ i ∉ z.storage
  borrowed : ∀ i ∈ [c.source.addr,v.addr,(if b then c.b else c.a).cache,
    (if b then c.b else c.a).addr,c.old.addr,c.source.cache,v.cache], i ≠ z.addr ∧ i ∉ z.storage
  valid : ∃ base, Valid base pool es (Emit.ticket (staged s c b) c.query)
  clip : Nonempty (Clipped (extend phy c b v) (Emit.ticket (staged s c b) c.query))

variable {s u : State} {z : SiteData} {b : Bool} {c : Contact} {v : Loc} {phy f : Heap}
    {pool : Finset Point} {es : Entries} {p q l r w : Word} {lane : List Loc}

theorem OpeningContact.pop (a : OpeningContact s z b c v phy pool es)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (empty : saved s (Emit.source 3) = .nil)
    (pop : Popped (Phase.ready s w) u z p q l r w)
    (frame : ProbeFrame u lane z p q l r w f) :
    Discovery (Walk.aimed u z b) f z b c v ∧ NewIssue (Walk.aimed u z b) f z b c v (extend phy c b v) pool es [] := by
  have keys : u.heap.keys = s.heap.keys := by
    rw [pop.heap,DCH.Unified.JoinDelete.keys_insert_eq]
    exact Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some head))
  have bank (i : Fin 10) : saved u (Emit.source i) = saved s (Emit.source i) := by
    rw [pop.bank,Phase.ready_fixed _ _ _ (show 10 ≤ 10+i.val by omega)]
  have read {i row} (off : i ≠ z.addr ∧ i ∉ z.storage)
      (lk : s.heap.lookup i = some row) : f.lookup i = some row := by
    have live : u.heap.lookup i = some row := by
      rw [pop.heap,Finmap.lookup_insert_of_ne _ off.1];exact lk
    rwa [frame.split.eq,Finmap.lookup_union_right off.2] at live
  have erase {i row} (off : i ≠ z.addr ∧ i ∉ z.storage)
      (lk : (s.heap.erase z.addr).lookup i = some row) :
      (f.erase z.addr).lookup i = some row := by
    rw [Finmap.lookup_erase_ne off.1] at lk ⊢
    exact read off lk
  have discovered : Discovery (Walk.aimed u z b) f z b c v := by
    obtain ⟨x,src,node,adj⟩ := a.data.source
    obtain ⟨y,nbr,cache⟩ := a.data.neighbor
    obtain ⟨opp,t,face,name⟩ := a.data.opposite
    have off (i : Fin 10) : Emit.source i ≠ arg 7 := by
      intro eq
      have h := congrArg Fin.val eq
      change 10 + i.val = 7 at h
      omega
    obtain ⟨_,_,_,left,right,diff⟩ := frame.detached
    refine ⟨a.data.fresh.trans (congrArg (fun k : Finset ℕ => k.sup Nat.succ) keys.symm),
      fun i h => by rw [Walk.aimed_keep _ _ _ _ (off i),bank,
        ← Walk.aimed_keep s z b _ (off i),a.data.blank _ h],
      by rw [Walk.aimed_target,pop.target ⟨left,right,diff⟩,← Walk.aimed_target,a.data.target],
      ⟨x,read (a.borrowed _ (by simp)) src,node,adj⟩,⟨y,read (a.borrowed _ (by simp)) nbr,cache⟩,
      read (a.borrowed _ (by simp)) a.data.outsideCache,
      ⟨read (a.borrowed _ (by simp)) opp,t,read (a.borrowed _ (by simp)) face,name⟩,
      a.data.facing,a.data.inv,a.data.line,?_,erase (a.borrowed _ (by simp)) a.data.edge,
      erase (a.borrowed _ (by simp)) a.data.cache,a.data.diff⟩
    obtain ⟨_,⟨i,lo⟩,⟨j,hi⟩,left,right,_⟩ := frame.detached
    cases b
    · exact ⟨i,(Finmap.lookup_erase_ne left.symm).trans lo⟩
    exact ⟨j,(Finmap.lookup_erase_ne right.symm).trans hi⟩
  have ticket : Emit.ticket (staged (Walk.aimed u z b) c b) c.query = Emit.ticket (staged s c b) c.query := by
    unfold Emit.ticket
    congr 1
    · exact congrArg (fun k : Finset ℕ => k.sup Nat.succ) keys
    funext i
    change (staged (Walk.aimed u z b) c b).reg (slot (Emit.source i)) = (staged s c b).reg (slot (Emit.source i))
    simp only [staged,Store.put,Function.update_apply]
    have ne : Emit.source i ≠ arg 7 := by
      intro eq
      have h := congrArg Fin.val eq
      change 10 + i.val = 7 at h
      omega
    split_ifs <;> first | rfl | exact (Walk.aimed_keep _ _ _ _ ne).trans (bank i)
  have inc : Seed.Contains phy f := by
    intro i row lk
    obtain ⟨fix,off⟩ := a.protectedRows _ (Finmap.mem_of_lookup_eq_some lk)
    exact read ⟨fix.1,off⟩ (a.sub _ _ lk)
  exact ⟨discovered,NewIssue.of_stream discovered (fun _ _ lk => (swapSplit frame.split).read lk)
    ((Walk.aimed_keep _ _ _ _ (by decide)).trans frame.cur)
    ((Walk.aimed_keep _ _ _ _ (by decide)).trans frame.zero)
    ((Walk.aimed_keep _ _ _ _ (by decide)).trans ((bank 3).trans empty)) trivial (by simp) (by simp) inc
    (fun i m => (a.protectedRows i m).1) (Finmap.mem_of_lookup_eq_some frame.head)
    (by rw [ticket];exact a.valid) (by rw [ticket];exact a.clip)⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
