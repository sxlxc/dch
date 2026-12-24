module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalLists
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ExitBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

namespace Phase

def extras (z : SiteData) := (z.lo.line.map Line.addr).toList ++
  (z.hi.line.map Line.addr).toList ++ (z.owner.map OwnerRec.addr).toList ++ z.storage.keys.toList

theorem ids_eq (z : SiteData) : z.ids = z.addr :: z.lo.addr :: z.hi.addr :: extras z := by
  simp [SiteData.ids,extras]

theorem aux_line {z : SiteData} {l : Line} (m : l ∈ z.lo.line ∨ l ∈ z.hi.line) :
    l.addr ∈ extras z := by
  rcases m with m|m <;> simp [extras,show _ = some l from m]

def ReadsOn (h g : Heap) (is : List ℕ) :=
  ∀ i ∈ is, ∀ row, h.lookup i = some row → g.lookup i = some row

variable {h g : Heap} {xs : List SiteData} {z : SiteData}

theorem transfer_payload (data : Payload h z)
    (move : ReadsOn h g (z.lo.addr :: z.hi.addr :: extras z)) : Payload g z := by
  refine ⟨⟨move _ (by simp) _ data.low.1,fun l m =>
    move _ (.tail _ (.tail _ (aux_line (.inl m)))) _ (data.low.2 l m)⟩,
    ⟨move _ (by simp) _ data.high.1,fun l m =>
    move _ (.tail _ (.tail _ (aux_line (.inr m)))) _ (data.high.2 l m)⟩,
    ?_,data.closed,data.tree⟩
  intro i row lk
  have m : i ∈ extras z := List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)))
  exact move _ (.tail _ (.tail _ m)) _ (data.sub _ _ lk)

inductive Linked (h : Heap) : List SiteData → Prop
  | nil : Linked h []
  | cons {z : SiteData} {xs p}
      (row : h.lookup z.addr = some (siteRow z p (front (xs.map SiteData.addr))))
      (payload : Payload h z) (tail : Linked h xs) : Linked h (z::xs)

theorem Linked.move (rows : Linked h xs) (keep : ReadsOn h g (xs.flatMap SiteData.ids)) :
    Linked g xs := by
  induction rows with
  | nil => exact .nil
  | cons row data _ ih =>
    rw [List.flatMap_cons,ids_eq] at keep
    exact .cons (keep _ (List.mem_append_left _ List.mem_cons_self) _ row)
      (transfer_payload data (fun _ m => keep _ (List.mem_append_left _ (.tail _ m))))
      (ih (fun _ m => keep _ (List.mem_append_right _ m)))

theorem Linked.layout (rows : Linked h xs) (nd : (xs.flatMap SiteData.ids).Nodup) :
    ∃ f, Mixed f h (front (xs.map SiteData.addr)) xs [] xs ∧
      ∀ i ∉ xs.map SiteData.addr, f.lookup i = h.lookup i := by
  induction xs generalizing h with
  | nil => exact ⟨_,.nil,by simp⟩
  | cons z xs ih =>
    cases rows with
    | @cons _ _ p row data tail =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    have off (i) (m : i ∈ xs.flatMap SiteData.ids) : i ≠ z.addr :=
      (nd.2.2 _ (by simp [ids_eq]) _ m).symm
    obtain ⟨f,part,rest⟩ := ih (h:=h.erase z.addr)
      (tail.move (fun i m _ lk => (Finmap.lookup_erase_ne (off i m)).trans lk)) nd.2.1
    have eq : (h.erase z.addr).insert z.addr (siteRow z p (front (xs.map SiteData.addr))) = h := by
      apply Finmap.ext_lookup
      intro i
      by_cases e : i = z.addr
      · subst i;rw [Finmap.lookup_insert,row]
      rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_erase_ne e]
    refine ⟨f,?_,?_⟩
    · rw [← eq]
      refine .pass part (transfer_payload data ?_) Finmap.notMem_erase_self
      intro i m r read
      have aux : i ∉ xs.map SiteData.addr := by
        intro bad
        obtain ⟨y,mem,rfl⟩ := List.mem_map.mp bad
        exact nd.2.2 _ (by rw [ids_eq];exact .tail _ m) _
          (List.mem_flatMap.mpr ⟨y,mem,by simp [ids_eq]⟩) rfl
      have ne : i ≠ z.addr := by
        intro e
        have hd := nd.1
        rw [ids_eq,List.nodup_cons] at hd
        exact hd.1 (e ▸ m)
      rw [rest _ aux,Finmap.lookup_erase_ne ne,read]
    intro i m
    simp only [List.map_cons,List.mem_cons,not_or] at m
    rw [rest _ m.2,Finmap.lookup_erase_ne m.1]

end Phase

end DCH.Unified.Merger.DisjointCoreTwoPhase
