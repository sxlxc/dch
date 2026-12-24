module
public import DCH.Unified.Merger.SpineCore.ThreadStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

variable {g h f : Heap} {ps : List Patch} {xs ys zs : List SiteData} {s : Mem}
  {tape root : Word} {p : Option ℕ}

theorem join_split (m : Mask g h ps) (sp : Split s.heap h f) (a : Site g ps p)
    {i : ℕ} (b : Site g ps (some i)) :
    Split (joinAt s.heap p i) (joinAt h p i) f := by
  exact separate (separate sp m a.valid 8 (.ptr i))
    (install m (fun _ e => (a _ e).2) b.valid) b.valid 7 (optPtr p)

theorem walk_runs (plan : Scan xs ys zs) (l : Feed g ps xs) (r : Feed g ps ys)
    (m : Mask g h ps) (sp : Split s.heap h f) (prev : Site g ps p)
    (a : At s p xs ys tape root) :
    ∃ u t, walk.Runs s u (32*(xs.length+ys.length)+1) s.size ∧
      ((storeNext 8).toRoutine 8).Runs u t 4 u.size ∧
      Split t.heap (stitch h p zs) f ∧ Mask g (stitch h p zs) ps ∧
      t.reg 0 = tape ∧ t.reg 9 = root := by
  induction plan generalizing s h p with
  | stop =>
    have ev := store_exec 8 a.nil a.c (active m sp prev.valid)
    rw [a.nil] at ev
    refine ⟨s,_,(whileNeq_done (a.a.trans a.nil.symm)).mono (by omega) le_rfl,
      (Step.sound _ _ ev).1.mono (by decide) le_rfl,
      separate sp m prev.valid 8 .nil,?_,a.report,a.top⟩
    exact install (q:=none) m (fun _ e => (prev _ e).2) (by simp [Valid])
  | @skip z xs ys zs owned tail ih =>
    obtain ⟨⟨_,lk,nxt,_,own⟩,_⟩ := l.1.read m sp
    obtain ⟨v,ev,b,hp⟩ := skip_exec a owned lk nxt own
    have first := (Step.sound tick 8 ev).1.mono (show tick.cost ≤ 29 by decide)
      (show s.size + tick.allocs ≤ s.size from le_rfl)
    obtain ⟨u,t,go,more,done⟩ := ih l.2 r m (hp.symm ▸ sp : Split v.heap h f) prev b
    have cur : s.reg 1 = .ptr z.addr := a.a
    have sz := first.output_size
    exact ⟨u,t,(whileNeq_step (by simp [cur,a.nil]) first go).mono
      (by rw [List.length_cons];omega) (by omega),more,done⟩
  | @take z xs ys zs free tail ih =>
    obtain ⟨⟨_,lk,nxt,hi,own⟩,_,rd,kind⟩ := l.1.read m sp
    obtain ⟨v,ev,b,hp⟩ := emit_exec a free (active m sp prev.valid) lk nxt hi own rd kind
    have first := (Step.sound tick 8 ev).1.mono (show tick.cost ≤ 29 by decide)
      (show s.size + tick.allocs ≤ s.size from le_rfl)
    have permit := l.1.allow free
    have masks := join_mask m prev permit
    have out : Split v.heap (joinAt h p z.addr) f := by rw [hp];exact join_split m sp prev permit
    obtain ⟨left,right⟩ := Feed.turn l.2 r z
    obtain ⟨u,t,go,more,done⟩ := ih left right masks out permit b
    have cur : s.reg 1 = .ptr z.addr := a.a
    have sz := first.output_size
    refine ⟨u,t,(whileNeq_step (by simp [cur,a.nil]) first go).mono ?_ (by omega),more,done⟩
    rw [List.length_cons]
    unfold turn
    split <;> dsimp only <;> omega

theorem loop_runs (plan : Scan xs ys zs) (l : Feed g ps xs) (r : Feed g ps ys)
    (m : Mask g h ps) (sp : Split s.heap h f) (prev : Site g ps p)
    (a : At s p xs ys tape root) :
    ∃ t, loop.Runs s t (32*(xs.length+ys.length)+6) s.size ∧
      Split t.heap (stitch h p zs) f ∧ Mask g (stitch h p zs) ps ∧
      t.reg 0 = tape ∧ t.reg 9 = root := by
  obtain ⟨_,_,go,more,res⟩ := walk_runs plan l r m sp prev a
  exact ⟨_,(Routine.seq_runs 8 go more).mono (by omega) (max_le le_rfl go.output_size),res⟩

end DCH.Unified.Merger.SpineCore.Init
