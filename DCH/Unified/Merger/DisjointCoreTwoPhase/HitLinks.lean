module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open scoped Classical

/-- A two-point hit can be read from the successor link of the first
locator or from a saved shortcut. Single-point hits need no edge. -/
structure HitLinks (h : Heap) (x : Data) (side : Bool) (xs : List SiteData) : Prop where
  live : Direct.Live x h (!side)
  unique : ((x.lane (!side)).map Loc.addr).Nodup
  link : ∀ z ∈ xs, ∀ b ∈ [z.lo,z.hi], b.kind = .established →
    ∀ l ∈ b.line, ∀ a ∈ l.hitA, ∀ c ∈ l.hitB,
    (a ∈ x.lane (!side) ∧ c ∈ x.lane (!side) ∧
      ∃ r, h.lookup a.addr = some r ∧ r 1 = .ptr c.addr) ∨
      ∃ k ∈ x.cuts (!side), k.left = a ∧ k.right = c

theorem HitLinks.oriented {h x side xs} (links : HitLinks h x side xs) :
    Oriented x side xs := by
  intro z mz b mb kind l ml a ma c mc
  rcases links.link z mz b mb kind l ml a ma c mc with ⟨mem,other,r,lk,next⟩|cut
  · obtain ⟨pre,post,eq⟩ := List.append_of_mem mem
    obtain ⟨t,read,hd,_⟩ := links.live.row eq
    obtain rfl := Option.some.inj (read.symm.trans lk)
    rw [hd] at next
    cases post with
    | nil => cases next
    | cons v post =>
      have same : v.addr = c.addr := Word.ptr.inj next
      have id : v = c :=
        (List.inj_on_of_nodup_map links.unique) (by simp [eq]) other same
      exact .inl ⟨rfl,pre,post,by rwa [← id]⟩
  exact .inr cut

end DCH.Unified.Merger.DisjointCoreTwoPhase
