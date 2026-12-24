module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderChange
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardReach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open Dispatch Phase Fusion
open scoped Classical

variable {s : State} {z : SiteData} {p q l r w : Word} {xs : List SiteData}

private theorem starts {f back stop start vs} (h : Path f back stop start vs) :
    start = stop ∨ ∃ i, start = .ptr i := by
  cases h with
  | done => exact .inl rfl
  | step => exact .inr ⟨_,rfl⟩

def compatible (l r : Word) :=
  l = r ∨ (∃ i, l = .ptr i) ∧ ∃ i, r = .ptr i

theorem SiteReady.reopen_bracket (data : SiteReady (ready s w) z p q l r w)
    (tag : action z = .reopen) : compatible (field s.heap z.addr 7) (field s.heap z.addr 8) := by
  have hd : s.heap.lookup z.addr = some (siteRow z p q l r w) := data.site
  rw [field,field,hd]
  change compatible l r
  obtain ⟨u,pop,_⟩ := dispatch_at data.cur data
  have loc := data.localData u pop
  rw [tag] at loc
  cases loc with
  | reopen a =>
    obtain ⟨i,free⟩ := a.free
    have lt : i - 1 < z.entries.length := by have := free.real; omega
    have key : (z.entries.drop (i-1)).head? = some z.entries[i-1] := by
      simp [List.head?_drop,lt]
    obtain ⟨_,_,rows,_⟩ := a.probe.divide i _ free key
    rcases starts rows.left with eq|right
    · exact .inl eq.symm
    exact (starts rows.right).imp_right fun left => ⟨left,right⟩

private theorem other (w : Word) : ∃ v : ℝ, Word.scalar v ≠ w := by
  by_cases eq : Word.scalar 0 = w
  · exact ⟨1,by rw [← eq];simp⟩
  exact ⟨0,eq⟩

/-- On any input dispatching to reopen, changing just the inverted header
field can defeat both loop invariants without changing the geometric input. -/
theorem TwoPhaseInput.inverted_header {d J G old I K side pivot L flip extra}
    (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (tag : action z = .reopen) :
    ∃ t, TwoPhaseInput t d J G old (z::xs) I K side pivot L flip extra ∧ t.reg = s.reg ∧
      ∀ limit rays picks, (¬ ForwardValid t (z::xs) limit rays picks) ∧
        ¬ Phase.Valid t (z::xs) limit rays picks := by
  have inv : z.lo.kind = .inverted ∨ z.hi.kind = .inverted := by
    by_contra! h
    have ne (k : Kind) (d : k ≠ .inverted) : k.code ≠ Kind.inverted.code := by
      cases k <;> norm_num [Kind.code]; contradiction
    simp only [action,choose,ne _ h.1,ne _ h.2,Word.scalar.injEq,ite_false] at tag
    split_ifs at tag
  obtain ⟨⟨p,q,l,r,_,_,hd,_⟩,_⟩ := input.rows
  have bad : ∃ a b, (z.lo.kind ≠ .inverted → a = l) ∧
      (z.hi.kind ≠ .inverted → b = r) ∧ ¬ compatible a b := by
    rcases inv with h|h
    · obtain ⟨v,ne⟩ := other r
      exact ⟨.scalar v,r,fun e => (e h).elim,fun _ => rfl,by simp [compatible,ne]⟩
    obtain ⟨v,ne⟩ := other l
    exact ⟨l,.scalar v,fun _ => rfl,fun e => (e h).elim,by simp [compatible,Ne.symm ne]⟩
  obtain ⟨a,b,lo,hi,no⟩ := bad
  let t := HeaderFrame.put s z p q a b (front (xs.map SiteData.addr))
  have invalid : ¬ compatible (field t.heap z.addr 7) (field t.heap z.addr 8) := by
    rw [field,field,show t.heap.lookup z.addr = some (siteRow z p q a b
      (front (xs.map SiteData.addr))) from Finmap.lookup_insert _]
    exact no
  refine ⟨t,HeaderFrame.change_header input hd lo hi,rfl,fun _ _ _ => ⟨fun ok => ?_,fun ok => ?_⟩⟩
  · obtain ⟨_,_,_,_,_,_,_,data⟩ := ok.live .base
    exact invalid (data.reopen_bracket tag)
  obtain ⟨_,_,_,_,_,_,_,_,data⟩ := ok.live .base
  exact invalid (data.reopen_bracket tag)

end DCH.Unified.Merger.DisjointCoreTwoPhase
