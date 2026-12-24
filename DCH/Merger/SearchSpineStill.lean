module

public import DCH.Merger.SearchSpineShadow
import Mathlib.Tactic

/-! A pin at a boundary of the edit belongs to either piece
and remains valid after publication. Only the open interval can need
new attachments. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links
variable {d e l r : Point} {α β : Signal} {k : Cut}
  {g : Store} {dir rev : Bool} {at_ : ℝ} {ptr : Ref}

theorem Line.width (h : Line a b xs) : a.1≤b.1 :=
  h.increasing.elim (fun eq => (congrArg Prod.fst eq).le) LT.lt.le

theorem Stretch.stable (s : Stretch k a b l r α β) (off : at_∉Ioo l.1 r.1)
    (old : Position b k.before at_ ptr) : Position b k.after at_ ptr := by
  by_cases pos : at_∈Icc l.1 r.1
  · obtain ⟨x,m,p⟩ := s.old.hits s.wide pos
    obtain ⟨y,n,q⟩ := s.fresh.hits s.wide pos
    have same : key x at_=key y at_ := by
      by_cases low : at_≤l.1
      · exact (key_start s.old m p low).2.trans (key_start s.fresh n q low).2.symm
      have high : r.1≤at_ := le_of_not_gt fun h => off ⟨lt_of_not_ge low,h⟩
      exact (key_stop s.old m p high).2.trans (key_stop s.fresh n q high).2.symm
    have was : Position b k.before at_ (atGuard b (key x at_)) := ⟨x,old_sub k m,p,rfl⟩
    exact ⟨y,fresh_sub k n,q,(Position.unique s.before old was).trans (congrArg _ same)⟩
  · exact s.elsewhere pos old

theorem Stretch.interior (s : Stretch k a b l r α β) (pos : at_∈Ioo l.1 r.1) :
    at_∈Ioo a.1 b.1 := ⟨s.front.width.trans_lt pos.1,pos.2.trans_le s.back.width⟩

theorem Stretch.attach {ps : List Point} {pins : Point → Ref} (s : Stretch k a b l r α β)
    (res : Valid g k.after) (sort : Ascending ps) (frame : d∉ps ∨ d.1∉Icc l.1 r.1 →
      Position b k.after d.1 (pins d)) :
    Position b k.after d.1 ((Spine.attach g pins k.fresh ps).ret d) := by
  by_cases m : d∈ps ∧ d.1∈Icc l.1 r.1
  · exact (attach_complete s.fresh s.after res (fresh_sub k) sort m.1
      (s.fresh.hits s.wide m.2)).mono (fresh_sub k)
  · rw [attach_frame (fun n h => m ⟨n,h.range s.fresh⟩)]
    exact frame (not_and_or.mp m)

end Spine
end DCH.Merger.ReversePatch
