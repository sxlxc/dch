module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackBands
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

variable {f g h : Heap} {z : SiteData} {p w : Word}

def cutHeap (z : SiteData) (p w : Word) : Heap :=
  descriptor z.lo .nil ∪ descriptor z.hi .nil ∪ single z.addr (siteRow z p w (.ptr z.addr))

private theorem combine (a : Seed.Contains f h) (b : Seed.Contains g h) :
    Seed.Contains (f ∪ g) h := by
  intro i r lk
  by_cases e : i ∈ f
  · rw [Finmap.lookup_union_left e] at lk;exact a _ _ lk
  rw [Finmap.lookup_union_right e] at lk;exact b _ _ lk

private theorem one {i : ℕ} {r : TieBookWrapper.Row} (lk : h.lookup i = some r) :
    Seed.Contains (single i r) h := by
  intro j q hit
  have eq : j = i := by simpa [single,Finmap.notMem_empty] using Finmap.mem_of_lookup_eq_some hit
  subst j
  rw [single,Finmap.lookup_insert] at hit
  exact lk.trans hit

private theorem ends {b : BoundRec}
    (bd : h.lookup b.addr = some (boundRow b))
    (lines : ∀ a ∈ b.line, h.lookup a.addr = some (lineRow a)) :
    Seed.Contains (descriptor b .nil) h := by
  refine combine ?_ (one bd)
  cases e : b.line with
  | none => exact fun _ _ lk => (Finmap.notMem_empty (Finmap.mem_of_lookup_eq_some lk)).elim
  | some a => exact one (lines a e)

theorem cutHeap_split (owner : z.owner = none) (empty : z.storage = ∅) (nd : z.ids.Nodup)
    (hd : h.lookup z.addr = some (siteRow z p w (.ptr z.addr)))
    (lo : h.lookup z.lo.addr = some (boundRow z.lo)) (hi : h.lookup z.hi.addr = some (boundRow z.hi))
    (lines : ∀ a, a ∈ z.lo.line ∨ a ∈ z.hi.line → h.lookup a.addr = some (lineRow a)) :
    Cuts (cutHeap z p w) z p w ∧ ∃ frame, Split h (cutHeap z p w) frame := by
  have sub : Seed.Contains (cutHeap z p w) h :=
    combine (combine (ends lo fun a m => lines a (.inl m))
      (ends hi fun a m => lines a (.inr m))) (one hd)
  obtain ⟨frame,part,_⟩ := DisjointCoreFront.separate sub
  have facts : Cleanup.isolated z.lo .nil ∧ Cleanup.isolated z.hi .nil ∧
      (descriptor z.lo .nil).Disjoint (descriptor z.hi .nil) ∧
      (descriptor z.lo .nil ∪ descriptor z.hi .nil).Disjoint
        (single z.addr (siteRow z p w (.ptr z.addr))) := by
    cases a : z.lo.line <;> cases b : z.hi.line <;>
      simp [SiteData.ids,owner,empty,Cleanup.isolated,descriptor,a,b,lineHeap,Finmap.Disjoint,single,Finmap.notMem_empty] at nd ⊢ <;>
      grind only
  obtain ⟨left,right,diff,off⟩ := facts
  refine ⟨⟨?_,.cons .nil owner left right diff Finmap.notMem_empty off,empty,owner⟩,frame,part⟩
  have m : z.addr ∈ single z.addr (siteRow z p w (.ptr z.addr)) := by simp [single]
  rw [cutHeap,Finmap.lookup_union_right (fun hit => off _ hit m),single,Finmap.lookup_insert]

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
