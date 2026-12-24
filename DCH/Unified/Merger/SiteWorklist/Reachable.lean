module

public import DCH.Unified.Merger.SiteWorklist.Contacts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open Active Harvest Fusion Inversion
variable {i : ℕ} {s : State} {base f g h k : Rows 10} {xs ys zs : List Site}
    {bs : List Span} {x : Site}

variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}

theorem Simple.references (tr : Simple d f xs ys) (lk : f.lookup i = some (contact s))
    (m : Referenced i xs) : Referenced i ys := by
  induction tr with
  | done => exact m
  | @ray x xs ys e st _ ih =>
    apply ih
    obtain ⟨_,_,j,r,_,_,ptr,read,tag,_⟩ := st
    have ne : j ≠ i := by
      intro eq
      subst j
      rw [lk,Option.some.injEq] at read
      subst r
      simp [Kind.tag,contact] at tag
    cases b : e.back <;> simp [b,Referenced,Ray.Exit.update] at ptr m ⊢ <;> grind
  | finish gap _ ih =>
    simp [Referenced,archived] at m ⊢
    exact m.imp_right ih
  | probe ch _ ih =>
    cases ch with
    | pause =>
      simp [Referenced,paused] at m ⊢
      exact m.imp_right ih
    | split =>
      apply ih
      simp [Referenced,childL,childR] at m ⊢
      rcases m with (l|r)|tail
      · exact .inl (.inl l)
      · exact .inr (.inl (.inr r))
      exact .inr (.inr tail)

theorem reachable {w v : Word} {packets jobs b : List Site} (a : Contacts base h xs)
    (p : WorklistRep h v packets f) (rel : List.Forall₂ Rel (solids xs) ys)
    (ar : WorklistRep h w ys k) (link : Packet.Attached packets (fused f xs) jobs)
    (run : Simple d k jobs.reverse b) :
    Contacts base h (ys++b.reverse) := by
  refine ⟨a.1,?_⟩
  intro i n m
  obtain ⟨ref,u,lk⟩ := a.2 i n m
  refine ⟨?_,u,lk⟩
  rcases passContact (p.includes _ _ lk) ref rel link with hit|hit
  · obtain ⟨y,mem,side⟩ := hit
    exact ⟨y,List.mem_append.mpr (.inl mem),side⟩
  obtain ⟨y,mem,side⟩ := run.references (ar.includes _ _ lk) hit
  exact ⟨y,List.mem_append.mpr (.inr (List.mem_reverse.mpr mem)),side⟩

end DCH.Unified.Merger.SiteWorklist
