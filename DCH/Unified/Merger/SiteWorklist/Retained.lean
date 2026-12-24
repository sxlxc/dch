module

public import DCH.Unified.Merger.SiteWorklist.Bridge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Harvest
open Fusion

variable {s : State} {base g f h : Rows 10} {x : Site} {xs ys : List Site}
    {bs : List Span} {i : ℕ}

open Active

theorem fused_eq {S T : Finset Point} {H : Finset Shortcut}
    (c : Codec S T H) (bands : List (DCH.Merger.SiteBand S T H))
    (matches' : spans base xs = bands.map c.pack) :
    fused base xs = (DCH.Merger.SiteBand.fuse bands).map c.pack := by
  have eq : spans base xs.reverse = (spans base xs).reverse := by
    simp [spans,List.filter_reverse]
  rw [fused,eq,matches']
  exact Fusion.encode c bands

theorem saved {v : Word} (r : WorklistRep base v xs g) (ok : ∀ x ∈ xs, Usable base x) :
    reserve (solids xs) = reserve xs := by
  induction r with
  | nil => rfl
  | @cons i x xs tree rest one _ _ _ ih =>
    have tail := ih (fun y m => ok y (.tail _ m))
    cases p : x.cell.polarity
    · simp [solids,p,reserve] at tail ⊢
      exact tail
    obtain ⟨mode,nil,_⟩ := ok x List.mem_cons_self p
    have zero : x.phi = 0 := by
      simp only [Site.Owns,mode,ite_true] at one
      obtain ⟨_,h⟩ := one
      rcases h with ⟨_,_,z,_⟩|⟨_,_,_,⟨_,_,e,_⟩,_⟩
      · exact z
      simp [nil] at e
    simpa [solids,p,reserve,zero] using tail

variable {S T : Finset Point} {H : Finset Shortcut} {read : Decoder S T H}
    {v : Word} {packets : List Site} {bill : ℕ}

def Contacts (base k : Rows 10) (ys : List Site) :=
  Seed.Contains base k ∧ ∀ i, i ∉ base → i ∈ k →
    Referenced i ys ∧ ∃ s : State, k.lookup i = some (Inversion.contact s)

private theorem distinct (trace : History read g xs h ys bill)
    (trees : WorklistRep base v packets g) :
    ∃ k, Seed.Contains base k ∧ WorklistRep k v packets h ∧ ∀ i, i ∈ k → i ∈ g → i ∈ base := by
  induction trace generalizing base with
  | done => exact ⟨base,fun _ _ lk => lk,trees,fun _ m _ => m⟩
  | step mv _ _ charge more ih =>
    cases mv <;> try exact ih trees
    case hit b u is zs ds q cost ctx data eq tr live n _ =>
      obtain ⟨k,inc,p,dis⟩ := ih (trees.addRow n (Inversion.contact u))
      refine ⟨k,?_,p,?_⟩
      · intro j r lk
        have ne : j ≠ Inversion.freshId u := fun e =>
          n (trees.sub (e ▸ Finmap.mem_of_lookup_eq_some lk))
        exact inc _ _ (by rw [Finmap.lookup_insert_of_ne _ ne,lk])
      intro j m old
      have inBase := dis j m (Finmap.mem_insert.mpr (.inr old))
      exact (Finmap.mem_insert.mp inBase).resolve_left (fun e => n (e ▸ old))

theorem retain (trace : History read g xs h ys bill) (trees : WorklistRep base v packets g) :
    ∃ k, Contacts base k ys ∧ WorklistRep k v packets h := by
  obtain ⟨k,inc,p,dis⟩ := distinct trace trees
  refine ⟨k,⟨inc,?_⟩,p⟩
  intro i n m
  obtain ⟨ref,u,lk⟩ := trace.ownership.2 i (fun a => n (dis i m a)) (p.sub m)
  obtain ⟨r,e⟩ := Finmap.mem_iff.mp m
  have eq := p.includes _ _ e
  exact ⟨ref,u,e.trans (eq.symm.trans lk)⟩

end Harvest

end DCH.Unified.Merger.SiteWorklist
