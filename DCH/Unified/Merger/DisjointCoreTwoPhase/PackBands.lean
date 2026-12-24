module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BandStack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete
open FingerTree24Mut (Step)
open scoped Classical

variable {S T : Finset Point} {H D : Finset Shortcut}
    {tab : CandidateTable T} {blocks old : List (HeldSegment S D tab)}
    {x : Data} {side : Bool} {τ : PerturbCmp.Params} {d : Heap}
    {rel : SiteBand S T H → SiteData → Prop} {bs : List (SiteBand S T H)}
    {zs prior : List SiteData} {n : ℕ} {base f h : Heap} {w : Word} {s : State}

theorem BandStack.loop_runs (stack : BandStack (fun j b => j.Valid base x side τ b) f rel h w bs zs blocks n)
    (hp : Split s.heap h d) (cur : saved s (arg 3) = w) (zero : saved s (arg 9) = .nil)
    (tape : BandTape base x side τ d (saved s (cell 25)) old)
    (ret : Retained base .nil f (saved s (cell 31)) prior) :
    ∃ t g u, packLoop.Runs s t (380*bs.length+1) s.size ∧ t.size + n = s.size ∧
      Split t.heap u g ∧ BandTape base x side τ u (saved t (cell 25)) (blocks.reverse ++ old) ∧
      Retained base .nil g (saved t (cell 31)) (zs.reverse ++ prior) ∧
      saved t (arg 3) = .nil ∧
      ∀ i, i ≠ arg 3 → i ≠ cell 31 → i ≠ cell 25 → saved t i = saved s i := by
  induction bs generalizing s h f w zs n prior d blocks old with
  | nil =>
    cases stack
    exact ⟨s,_,_,whileNeq_done (cur.trans zero.symm),rfl,swapSplit hp,tape,ret,cur,fun _ _ _ _ => rfl⟩
  | cons b bs ih =>
  cases stack with
  | @ordinary h w _ zs blocks n a b p z tail data _ fresh =>
    have sub : Seed.Contains f s.heap := by
      exact fun _ _ lk => hp.read (Divide.include_insert fresh _ _ _ (tail.contains _ _ lk))
    obtain ⟨v,step,sz,hv,more,ptr,bank⟩ :=
      retain_runs cur zero (p:=p) (w:=w) (hp.read (Finmap.lookup_insert _)) data sub
    let row := siteRow z p (saved s (cell 31))
    have off : z.addr ∉ f := by
      intro m
      obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
      exact fresh (Finmap.mem_of_lookup_eq_some (tail.contains _ _ lk))
    have acc : Retained base .nil (f.insert z.addr row) (saved v (cell 31)) (z::prior) := by
      rw [ptr];exact .cons ret data off
    have next : Split v.heap (h.insert z.addr row) d := by
      refine ⟨?_,fun i m => hp.sep i (by simpa only [Finmap.mem_insert] using m)⟩
      rw [hv,hp.eq,← Finmap.insert_union,Finmap.insert_insert,Finmap.insert_union]
    obtain ⟨t,g,u,go,size,out,jobs,retained,last,save⟩ := ih (tail.insert fresh row) next more
      ((bank _ (by decide) (by decide)).trans zero)
      (by rw [bank _ (by decide) (by decide)];exact tape) acc
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];simp
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ⟨t,g,u,(whileNeq_step ne step go).mono (by omega) (by omega),by omega,out,jobs,retained,last,
      fun i x y z => (save i x y z).trans (bank i x y)⟩
  | @cuts _ dead h w _ zs blocks n l r p z tail part rows =>
    rw [part.eq] at hp
    obtain ⟨a,b⟩ := rows_disjoint_union_left.mp hp.sep
    have split : Split s.heap dead (h ∪ d) :=
      ⟨by rw [hp.eq,Finmap.union_assoc],rows_disjoint_union_right.mpr ⟨part.sep,a⟩⟩
    obtain ⟨v,step,hv,sz,more,bank⟩ := discard_runs cur zero split rows
    obtain ⟨t,g,u,go,size,out,jobs,retained,last,save⟩ := ih tail ⟨hv,b⟩ more
      ((bank _ (by decide)).trans zero) (prior:=prior) (old:=old)
      (by rw [bank _ (by decide)];exact tape) (by rw [bank _ (by decide)];exact ret)
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];simp
    simp only [List.length_cons]
    exact ⟨t,g,u,(whileNeq_step ne step go).mono (by omega) (by omega),by omega,out,jobs,retained,last,
      fun i x y z => (save i x y z).trans (bank i x)⟩


  | @pair h w _ zs blocks n j block e f' tail data fresh _ =>
    have off : j.addr ∉ d := hp.sep _ (Finmap.mem_insert.mpr (.inl rfl))
    have dis : h.Disjoint d := fun i m => hp.sep _ (Finmap.mem_insert.mpr (.inr m))
    have lookup := hp.read (show (h.insert j.addr (j.raw w)).lookup j.addr = _ from Finmap.lookup_insert _)
    have diff : j.addr ≠ j.lo.addr := fun e => fresh (e.symm ▸ Finmap.mem_of_lookup_eq_some
      (tail.contains _ _ (ret.rows.1 _ _ data.lr)))
    obtain ⟨v,step,hv,more,ptr,bank⟩ := pack_band cur zero lookup diff
    let row := j.packed w (saved s (cell 25))
    have next : Split v.heap h (d.insert j.addr row) := by
      apply swapSplit
      refine ⟨?_,rows_disjoint_insert_left (rows_disjoint_comm dis) fresh⟩
      rw [hv,hp.eq,← Finmap.insert_union,Finmap.insert_insert,rows_union_comm dis,Finmap.insert_union]
    have sz : v.size = s.size := by
      change v.heap.keys.card = s.heap.keys.card
      rw [hv,keys_insert_eq,Finset.insert_eq_of_mem
        (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lookup))]
    have acc : BandTape base x side τ (d.insert j.addr row) (saved v (cell 25)) (block::old) := by
      rw [ptr];exact .cons tape data off
    obtain ⟨t,g,u,go,size,out,jobs,retained,last,save⟩ := ih tail next more
      ((bank _ (by decide) (by decide)).trans zero) acc (prior:=prior)
      (by rw [bank _ (by decide) (by decide)];exact ret)
    have ne : s.reg (slot (arg 3)) ≠ s.reg (slot (arg 9)) := by
      rw [← reg_saved,← reg_saved,cur,zero];simp
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ⟨t,g,u,(whileNeq_step ne step go).mono (by omega) (by omega),by omega,out,jobs,retained,last,
      fun i x y z => (save i x y z).trans (bank i x z)⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
