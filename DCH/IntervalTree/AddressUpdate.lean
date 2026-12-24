module

public import DCH.IntervalTree.AddressRelocation
public import DCH.IntervalTree.AddressEpoch
import Mathlib.Tactic

/-! Across each public endpoint insertion, update canonical owners by
the emitted cuts and preserve the geometric spans of every unsplit
physical owner. New-root publication is included in both conclusions. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Set Cslib.Algorithms.Lean

def Root.Owns (a b : ℝ) (u : ℕ) : Root → Prop
  | .empty => False
  | .live h t => Owner a b h t u

def Root.sites : Root → List Site | .empty => [] | .live h t => Addressed.sites h t

theorem update_owner {a b : ℝ} (ord : a≤b) {g : ℕ} (hg : 2≤g) (s : State) (wf : s.Valid g)
    (x : ℝ) (u : ℕ) (stored : s.root.Owns a b u) :
    let out := (add g x s).ret
    out.1.root.Owns a b (redirect a b out.2 u) := by
  cases s with | mk rt n =>
    cases rt with
    | empty => contradiction
    | live h t =>
      have fresh : IsFresh (n+1) h t := ⟨wf.2.1,fun i hi => (wf.2.2 i hi).trans (Nat.lt_succ_self _)⟩
      let batch := (grow g x n (n+1) h t).ret
      let v := redirect a b batch.events u
      have converted : ForestOwner a b h batch.result n v := relocate_owner ord hg t wf.1 n (n+1) fresh x u stored
      have both := (show Owner a b h t u from stored).both
      have oldK (y) (hy : y ∈ keys h t) : y ∈ batch.result.elems.flatMap (keys h) := (forest_keys hg t wf.1 x n (n+1) y).mpr (Or.inr hy)
      have af := oldK a both.1; have bf := oldK b both.2
      change (match batch.result with | .one q => Root.live h q | .two p q => .live (h+1) (pair n p q)).Owns a b v
      cases step : batch.result with
      | one q =>
        rw [step] at converted af bf
        simp only [Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil] at af bf
        rcases converted with ⟨r,hr,own⟩|⟨_,absent⟩
        · obtain rfl := List.mem_singleton.mp hr; exact own
        · exact (absent _ List.mem_cons_self ⟨af,bf⟩).elim
      | two p q =>
        rw [step] at converted af bf
        have parts : (pair n p q).2.entries = [entry h p,entry h q] := by simp [pair,Store.entries,Directory.link,Directory.page,Page.entries]
        rcases converted with ⟨r,hr,own⟩|⟨eq,absent⟩
        · apply Owner.child (pair n p q) (entry h r)
          · rw [parts]; exact List.mem_map_of_mem (f := entry h) hr
          · rw [entry_data]; exact own
        · rw [eq]; apply Owner.localNode
          · unfold Both; rw [keys_succ,parts]
            simpa [Growth.elems,entry_data] using And.intro af bf
          · intro c hc; rw [parts] at hc
            rcases List.mem_cons.mp hc with rfl|only
            · rw [entry_data]; exact absent p List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp only; rw [entry_data]; exact absent q (List.mem_cons_of_mem _ List.mem_cons_self)

theorem update_span {g : ℕ} (hg : 2≤g) (s : State) (wf : s.Valid g) (x : ℝ)
    (u : Site) (present : u ∈ s.root.sites) (survive : u.addr ∉ (add g x s).ret.2.map Event.old) :
    ∃ v ∈ (add g x s).ret.1.root.sites, v.addr=u.addr ∧ v.height=u.height ∧ u.span ⊆ v.span := by
  cases s with | mk rt n =>
    cases rt with
    | empty => contradiction
    | live h t =>
      let batch := (grow g x n (n+1) h t).ret
      obtain ⟨v,member,addr,level,span⟩ := unchanged_span hg t wf.1 n (n+1) x u present survive
      refine ⟨v,?_,addr,level,span⟩
      change v ∈ (match batch.result with | .one q => Root.live h q | .two p q => .live (h+1) (pair n p q)).sites
      change v ∈ allSites h batch.result at member
      cases step : batch.result with
      | one q => simpa [allSites,step,Growth.elems,Root.sites] using member
      | two p q =>
        have m : v ∈ sites h p ∨ v ∈ sites h q := by simpa [allSites,step,Growth.elems] using member
        apply List.mem_cons_of_mem; simpa [subSites,pair,Store.entries,Directory.link,Directory.page,Page.entries,entry_data] using m

end DCH.IntervalTree.BTree.Addressed
