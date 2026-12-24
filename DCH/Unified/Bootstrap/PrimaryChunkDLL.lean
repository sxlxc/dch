module

public import DCH.Unified.Bootstrap.PrimaryCallList
public import DCH.Unified.Bootstrap.PrimaryRBTree
public import DCH.IntervalTree.Chunks
public import DCH.Merger.Interface
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Part 3a-2a of the polymorphic 12-field primary catalog: owned point-ref lists
(`PtListOwned12`), chunk doubly-linked lists (`ChunkDLL12`), chunk-tree
representation (`ChunkTreeRep12`), sorted RB-tree toList lemmas, and real
hardware-`.release` destructors (`freeChunkDLL12`, `freeChunkTree12`,
`retireChunkDLL12`, `retireChunkTree12`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryChunkDLL
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open IntervalTree Kinetic DCH.Columns.TreeMachine RBTree RBNode RBColor
open DCH.Unified.Bootstrap.PrimaryTicket
open DCH.Unified.Bootstrap.PrimaryCallList
open DCH.Unified.Bootstrap.PrimaryRBTree
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open FingerTree.Code.Flow
open scoped Classical

/-! ### 1. Owned Point-Ref Lists (`PtListOwned12`) -/

section PtOwned

theorem rows_singleton_mem {a i : ℕ} {row : Fin 12 → Word} :
    i ∈ (Finmap.singleton a row : Rows 12) ↔ i = a := by
  simp

theorem rows_singleton_lookup_ne {a i : ℕ} {row : Fin 12 → Word} (h : i ≠ a) :
    (Finmap.singleton a row : Rows 12).lookup i = none :=
  Finmap.lookup_eq_none.mpr (by simp [h])

theorem rows_singleton_lookup_some {a i : ℕ} {row r : Fin 12 → Word}
    (rd : (Finmap.singleton a row : Rows 12).lookup i = some r) :
    i = a ∧ r = row := by
  have hm : i ∈ (Finmap.singleton a row : Rows 12) := Finmap.mem_of_lookup_eq_some rd
  have hi : i = a := rows_singleton_mem.mp hm
  subst hi; rw [Finmap.lookup_singleton_eq] at rd
  exact ⟨rfl, (Option.some.inj rd).symm⟩

/-- Exact owned singly-linked list of point-ref cells in `ptRows : Rows 12`:
field `0 = .ptr (tkAddr (tag q))`, field `1 = next`, fields `2..11 = .nil`.
Tracks both `headW` and `tailW` for `O(1)` forward tail-append. -/
def PtListOwned12 (tkAddr : ℕ → ℕ) (tag : Point → ℕ) (ptRows : Rows 12) :
    List ℕ → Word → Word → List Point → Prop
  | [], headW, tailW, [] => ptRows = ∅ ∧ headW = .nil ∧ tailW = .nil
  | [a], headW, tailW, [p] =>
    headW = .ptr a ∧ tailW = .ptr a ∧
    ∃ row, ptRows = Finmap.singleton a row ∧
      row 0 = .ptr (tkAddr (tag p)) ∧ row 1 = .nil ∧
      (∀ j : Fin 10, row (Fin.natAdd 2 j) = .nil)
  | a :: b :: as, headW, tailW, p :: q :: ps =>
    headW = .ptr a ∧ a ∉ b :: as ∧
    ∃ row rest, ptRows = rest.insert a row ∧ a ∉ rest.keys ∧
      row 0 = .ptr (tkAddr (tag p)) ∧ row 1 = .ptr b ∧
      (∀ j : Fin 10, row (Fin.natAdd 2 j) = .nil) ∧
      PtListOwned12 tkAddr tag rest (b :: as) (.ptr b) tailW (q :: ps)
  | _, _, _, _ => False

theorem PtListOwned12.keys_eq {tkAddr tag ptRows addrs headW tailW pts}
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts) :
    ptRows.keys = addrs.toFinset ∧ addrs.Nodup ∧ addrs.length = pts.length := by
  induction addrs generalizing ptRows headW pts with
  | nil =>
    cases pts with
    | nil => obtain ⟨rfl, _, _⟩ := h; simp
    | cons _ _ => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil =>
          obtain ⟨_, _, row, rfl, _⟩ := h
          refine ⟨by ext x; simp, by simp, rfl⟩
        | cons _ _ => exact False.elim h
    | cons b bs =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil => exact False.elim h
        | cons q qs =>
          obtain ⟨_, hnm, row, restRows, rfl, _, _, _, _, htail⟩ := h
          obtain ⟨hk, hnd, hlen⟩ := ih htail
          refine ⟨?_, List.nodup_cons.mpr ⟨hnm, hnd⟩, by simp [hlen]⟩
          ext x
          rw [Finmap.mem_keys, Finmap.mem_insert, ← Finmap.mem_keys, hk]
          simp

theorem PtListOwned12.card_eq {tkAddr tag ptRows addrs headW tailW pts}
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts) :
    ptRows.keys.card = pts.length := by
  obtain ⟨hk, hnd, hlen⟩ := h.keys_eq
  rw [hk, List.toFinset_card_of_nodup hnd, hlen]

theorem PtListOwned12.pointList12_self {tkAddr tag ptRows addrs headW tailW pts}
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts) :
    PointList12 tkAddr tag ptRows headW pts := by
  induction addrs generalizing ptRows headW pts with
  | nil =>
    cases pts with
    | nil => obtain ⟨_, rfl, _⟩ := h; rfl
    | cons _ _ => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil =>
          obtain ⟨rfl, _, row, rfl, r0, r1, _⟩ := h
          exact ⟨a, row, .nil, rfl, by simp, r0, r1, rfl⟩
        | cons _ _ => exact False.elim h
    | cons b bs =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil => exact False.elim h
        | cons q qs =>
          obtain ⟨rfl, _, row, restRows, rfl, haNot, r0, r1, _, htail⟩ := h
          have hsub : ∀ i r, restRows.lookup i = some r → (restRows.insert a row).lookup i = some r := by
            intro i r rd
            have hne : i ≠ a := fun eq => haNot (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
            exact (Finmap.lookup_insert_of_ne _ hne).trans rd
          exact ⟨a, row, .ptr b, rfl, Finmap.lookup_insert _, r0, r1, (ih htail).mono hsub⟩

theorem PtListOwned12.pointList12 {tkAddr tag ptRows frame addrs headW tailW pts}
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts) :
    PointList12 tkAddr tag (ptRows ∪ frame) headW pts :=
  h.pointList12_self.mono fun _ _ rd => by
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]

theorem PtListOwned12.closed4 {tkAddr tag ptRows addrs headW tailW pts} {tkKeys : Finset ℕ}
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts)
    (htk : ∀ p ∈ pts, tkAddr (tag p) ∈ tkKeys) :
    Closed4 (ptRows.keys ∪ tkKeys) ptRows ∧ ExtraNil4 ptRows := by
  induction addrs generalizing ptRows headW pts with
  | nil =>
    cases pts with
    | nil =>
      obtain ⟨rfl, _, _⟩ := h
      exact ⟨fun _ _ rd => by simp at rd, fun _ _ rd => by simp at rd⟩
    | cons _ _ => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil =>
          obtain ⟨_, _, row, rfl, r0, r1, rhi⟩ := h
          refine ⟨fun i r rd f addr hptr => ?_, fun i r rd j => ?_⟩
          · obtain ⟨rfl, hrEq⟩ := rows_singleton_lookup_some rd; rw [hrEq] at hptr
            fin_cases f
            · change row 0 = .ptr addr at hptr; rw [r0] at hptr; obtain rfl := Word.ptr.inj hptr
              exact Finset.mem_union_right _ (htk p (.head _))
            · change row 1 = .ptr addr at hptr; rw [r1] at hptr; cases hptr
            · change row 2 = .ptr addr at hptr; have h2 : row 2 = .nil := rhi 0; rw [h2] at hptr; cases hptr
            · change row 3 = .ptr addr at hptr; have h3 : row 3 = .nil := rhi 1; rw [h3] at hptr; cases hptr
          · obtain ⟨rfl, hrEq⟩ := rows_singleton_lookup_some rd; rw [hrEq]
            have hlt : j.val + 2 < 10 := by omega
            have hidx : Fin.natAdd 4 j = Fin.natAdd 2 ⟨j.val + 2, hlt⟩ := by ext; simp; omega
            rw [hidx, rhi ⟨j.val + 2, hlt⟩]
        | cons _ _ => exact False.elim h
    | cons b bs =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil => exact False.elim h
        | cons q qs =>
          obtain ⟨_, _, row, restRows, rfl, _, r0, r1, rhi, htail⟩ := h
          obtain ⟨hcRest, heRest⟩ := ih htail (fun x hx => htk x (.tail _ hx))
          obtain ⟨hkRest, _, _⟩ := htail.keys_eq
          have hbMem : b ∈ restRows.keys := hkRest.symm ▸ List.mem_toFinset.mpr (.head _)
          refine ⟨fun i r rd f addr hptr => ?_, fun i r rd j => ?_⟩
          · by_cases hi : i = a
            · subst hi; rw [Finmap.lookup_insert] at rd; obtain rfl := Option.some.inj rd
              fin_cases f
              · change row 0 = .ptr addr at hptr; rw [r0] at hptr; obtain rfl := Word.ptr.inj hptr
                exact Finset.mem_union_right _ (htk p (.head _))
              · change row 1 = .ptr addr at hptr; rw [r1] at hptr; obtain rfl := Word.ptr.inj hptr
                exact Finset.mem_union_left _ (by simp [Finmap.mem_keys, Finmap.mem_keys.mp hbMem])
              · change row 2 = .ptr addr at hptr; have h2 : row 2 = .nil := rhi 0; rw [h2] at hptr; cases hptr
              · change row 3 = .ptr addr at hptr; have h3 : row 3 = .nil := rhi 1; rw [h3] at hptr; cases hptr
            · rw [Finmap.lookup_insert_of_ne _ hi] at rd
              rcases Finset.mem_union.mp (hcRest i r rd f addr hptr) with h1 | h2
              · exact Finset.mem_union_left _ (by simp [Finmap.mem_keys, Finmap.mem_keys.mp h1])
              · exact Finset.mem_union_right _ h2
          · by_cases hi : i = a
            · subst hi; rw [Finmap.lookup_insert] at rd; obtain rfl := Option.some.inj rd
              have hlt : j.val + 2 < 10 := by omega
              have hidx : Fin.natAdd 4 j = Fin.natAdd 2 ⟨j.val + 2, hlt⟩ := by ext; simp; omega
              rw [hidx, rhi ⟨j.val + 2, hlt⟩]
            · rw [Finmap.lookup_insert_of_ne _ hi] at rd
              exact heRest i r rd j

theorem PtListOwned12.closed10 {tkAddr tag ptRows addrs headW tailW pts} {tkKeys : Finset ℕ}
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts)
    (htk : ∀ p ∈ pts, tkAddr (tag p) ∈ tkKeys) :
    Closed10 (ptRows.keys ∪ tkKeys) ptRows :=
  let ⟨hc4, hen⟩ := h.closed4 htk
  extraNil4_closed10 hc4 hen

theorem PtListOwned12.ends {tkAddr tag ptRows addrs headW tailW pts}
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts) :
    (addrs = [] ∧ pts = [] ∧ ptRows = ∅ ∧ headW = .nil ∧ tailW = .nil) ∨
    (∃ a p rH t q rT, headW = .ptr a ∧ tailW = .ptr t ∧
      pts.head? = some p ∧ pts.getLast? = some q ∧
      ptRows.lookup a = some rH ∧ rH 0 = .ptr (tkAddr (tag p)) ∧
      ptRows.lookup t = some rT ∧ rT 0 = .ptr (tkAddr (tag q)) ∧ rT 1 = .nil ∧
      (∀ j : Fin 10, rT (Fin.natAdd 2 j) = .nil) ∧ t ∈ addrs) := by
  induction addrs generalizing ptRows headW pts with
  | nil =>
    cases pts with
    | nil => obtain ⟨rfl, rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons _ _ => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil =>
          obtain ⟨rfl, rfl, row, rfl, r0, r1, rhi⟩ := h
          exact .inr ⟨a, p, row, a, p, row, rfl, rfl, rfl, rfl, by simp, r0, by simp, r0, r1, rhi, .head _⟩
        | cons _ _ => exact False.elim h
    | cons b bs =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil => exact False.elim h
        | cons q qs =>
          obtain ⟨rfl, hnm, row, restRows, rfl, _, r0, _, _, htail⟩ := h
          rcases ih htail with ⟨habs, _⟩ | ⟨_, _, _, t, ql, rT, _, rfl, _, hlast, _, _, rdT, rT0, rT1, rThi, htMem⟩
          · cases habs
          · have hneTA : t ≠ a := fun eq => hnm (eq ▸ htMem)
            refine .inr ⟨a, p, row, t, ql, rT, rfl, rfl, rfl, by simpa using hlast,
              Finmap.lookup_insert _, r0, (Finmap.lookup_insert_of_ne _ hneTA).trans rdT,
              rT0, rT1, rThi, .tail _ htMem⟩

theorem PtListOwned12.snoc {tkAddr tag ptRows addrs headW tailW pts} {g : ℕ}
    {row : Fin 12 → Word} {p : Point}
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts)
    (hg : g ∉ ptRows.keys)
    (hr0 : row 0 = .ptr (tkAddr (tag p))) (hr1 : row 1 = .nil)
    (hrhi : ∀ j : Fin 10, row (Fin.natAdd 2 j) = .nil) :
    match tailW with
    | .ptr tPtr =>
      ∃ tRow, ptRows.lookup tPtr = some tRow ∧
        PtListOwned12 tkAddr tag ((ptRows.insert g row).insert tPtr (Function.update tRow 1 (.ptr g)))
          (addrs ++ [g]) headW (.ptr g) (pts ++ [p])
    | _ =>
      addrs = [] ∧ pts = [] ∧ ptRows = ∅ ∧ headW = .nil ∧ tailW = .nil ∧
        PtListOwned12 tkAddr tag (Finmap.singleton g row) [g] (.ptr g) (.ptr g) [p] := by
  induction addrs generalizing ptRows headW pts with
  | nil =>
    cases pts with
    | nil =>
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, row, rfl, hr0, hr1, hrhi⟩
    | cons _ _ => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases pts with
      | nil => exact False.elim h
      | cons p0 ps =>
        cases ps with
        | nil =>
          obtain ⟨rfl, rfl, r0, rfl, f0, f1, fhi⟩ := h
          have hne : a ≠ g := fun eq => hg (by simp [eq])
          refine ⟨r0, by simp, rfl, by simp [hne], Function.update r0 1 (.ptr g), Finmap.singleton g row, ?_,
            by simp [hne], by simp [f0], by simp, fun j => by
              have hne1 : Fin.natAdd 2 j ≠ (1 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this; omega
              rw [Function.update_of_ne hne1, fhi j],
            rfl, rfl, row, rfl, hr0, hr1, hrhi⟩
          apply Finmap.ext_lookup; intro i
          by_cases hia : i = a
          · subst hia; simp
          · by_cases hig : i = g
            · subst hig; simp [hne.symm]
            · simp [Finmap.lookup_insert_of_ne _ hia, Finmap.lookup_insert_of_ne _ hig,
                rows_singleton_lookup_ne hia, rows_singleton_lookup_ne hig]
        | cons _ _ => exact False.elim h
    | cons b bs =>
      cases pts with
      | nil => exact False.elim h
      | cons p0 ps =>
        cases ps with
        | nil => exact False.elim h
        | cons q qs =>
          obtain ⟨rfl, hnm, r0, restRows, rfl, haNot, f0, f1, fhi, htail⟩ := h
          have hgRest : g ∉ restRows.keys := fun m => hg (by simp [Finmap.mem_keys, Finmap.mem_keys.mp m])
          have hneAG : a ≠ g := fun eq => hg (by subst eq; exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl)))
          rcases htail.ends with ⟨habs, _⟩ | ⟨_, _, _, tPtr, _, _, _, rfl, _, _, _, _, _, _, _, _, htMem⟩
          · cases habs
          · have hneAT : a ≠ tPtr := fun eq => hnm (eq ▸ htMem)
            obtain ⟨tRow, rdT, hrec⟩ := ih htail hgRest
            refine ⟨tRow, (Finmap.lookup_insert_of_ne _ hneAT.symm).trans rdT, rfl, ?_, r0,
              (restRows.insert g row).insert tPtr (Function.update tRow 1 (.ptr g)), ?_, ?_, f0, f1, fhi, hrec⟩
            · intro hm; rcases List.mem_cons.mp hm with rfl | hr
              · exact hnm (.head _)
              · rcases List.mem_append.mp hr with h1 | h2
                · exact hnm (.tail _ h1)
                · exact hneAG (List.mem_singleton.mp h2)
            · apply Finmap.ext_lookup; intro i
              by_cases hia : i = a
              · subst hia; simp [hneAG, hneAT]
              · by_cases hit : i = tPtr
                · subst hit; simp [hneAT.symm]
                · by_cases hig : i = g
                  · subst hig; simp [hneAG.symm, Finmap.lookup_insert_of_ne _ hit]
                  · simp [Finmap.lookup_insert_of_ne _ hia, Finmap.lookup_insert_of_ne _ hit,
                      Finmap.lookup_insert_of_ne _ hig]
            · intro hm
              have h1 := Finmap.mem_keys.mp hm
              rcases Finmap.mem_insert.mp h1 with hEq | hRest
              · exact hneAT hEq
              · rcases Finmap.mem_insert.mp hRest with hEq2 | hRest2
                · exact hneAG hEq2
                · exact haNot (Finmap.mem_keys.mpr hRest2)

/-- Split a `PtListOwned12` of length `k + 1 + m` (`m ≥ 1`) at its `k`-th node `mid`:
severing `mid[1] := .nil` partitions `ptRows` into two disjoint `PtListOwned12`s
representing `pts.take (k + 1)` and `pts.drop (k + 1)`. -/
theorem PtListOwned12.split_at {tkAddr tag ptRows addrs headW tailW pts} (k : ℕ)
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts)
    (hk : k + 1 < pts.length) :
    ∃ aMid rMid aNext ptL ptR,
      addrs[k]? = some aMid ∧ addrs[k + 1]? = some aNext ∧
      ptRows.lookup aMid = some rMid ∧ rMid 1 = .ptr aNext ∧
      ptRows.insert aMid (Function.update rMid 1 .nil) = ptL ∪ ptR ∧
      ptL.Disjoint ptR ∧
      PtListOwned12 tkAddr tag ptL (addrs.take (k + 1)) headW (.ptr aMid) (pts.take (k + 1)) ∧
      PtListOwned12 tkAddr tag ptR (addrs.drop (k + 1)) (.ptr aNext) tailW (pts.drop (k + 1)) := by
  induction k generalizing ptRows addrs headW pts with
  | zero =>
    cases addrs with
    | nil => cases pts <;> (try exact False.elim h); simp at hk
    | cons a rest =>
      cases rest with
      | nil =>
        cases pts with
        | nil => exact False.elim h
        | cons p ps => cases ps <;> (try exact False.elim h); simp at hk
      | cons b bs =>
        cases pts with
        | nil => exact False.elim h
        | cons p ps =>
          cases ps with
          | nil => exact False.elim h
          | cons q qs =>
            obtain ⟨rfl, _, row, restRows, rfl, haNot, r0, r1, rhi, htail⟩ := h
            let row' := Function.update row 1 .nil
            refine ⟨a, row, b, Finmap.singleton a row', restRows, rfl, rfl, Finmap.lookup_insert _, r1,
              ?_, ?_, ?_, htail⟩
            · apply Finmap.ext_lookup; intro i
              by_cases hia : i = a
              · subst hia; simp [row']
              · have hnmS : i ∉ (Finmap.singleton a row' : Rows 12) := fun m => hia (rows_singleton_mem.mp m)
                rw [Finmap.lookup_insert_of_ne _ hia, Finmap.lookup_insert_of_ne _ hia,
                    Finmap.lookup_union_right hnmS]
            · intro i h1 h2; obtain rfl := rows_singleton_mem.mp h1; exact haNot (Finmap.mem_keys.mpr h2)
            · refine ⟨rfl, rfl, row', rfl, by simp [row', r0], by simp [row'], fun j => ?_⟩
              have hne1 : Fin.natAdd 2 j ≠ (1 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this; omega
              dsimp only [row']; rw [Function.update_of_ne hne1, rhi j]
  | succ k ih =>
    cases addrs with
    | nil => cases pts <;> (try exact False.elim h); simp at hk
    | cons a rest =>
      cases rest with
      | nil =>
        cases pts with
        | nil => exact False.elim h
        | cons p ps => cases ps <;> (try exact False.elim h); simp at hk
      | cons b bs =>
        cases pts with
        | nil => exact False.elim h
        | cons p ps =>
          cases ps with
          | nil => exact False.elim h
          | cons q qs =>
            obtain ⟨rfl, hnm, row, restRows, rfl, haNot, r0, r1, rhi, htail⟩ := h
            have hk' : k + 1 < (q :: qs).length := by simp at hk ⊢; omega
            obtain ⟨aMid, rMid, aNext, ptL, ptR, hmid, hnext, hrdMid, hrMid1, hpart, hdisLR, hL, hR⟩ :=
              ih htail hk'
            have haNotMid : a ≠ aMid := fun eq => haNot (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hrdMid))
            have haNotU : a ∉ (ptL ∪ ptR).keys := by
              rw [← hpart]; intro hm
              rcases Finmap.mem_insert.mp (Finmap.mem_keys.mp hm) with hEq | hIn
              · exact haNotMid hEq
              · exact haNot (Finmap.mem_keys.mpr hIn)
            have haNotL : a ∉ ptL.keys := fun m => haNotU (by rw [Finmap.keys_union]; exact Finset.mem_union_left _ m)
            have haNotR : a ∉ ptR.keys := fun m => haNotU (by rw [Finmap.keys_union]; exact Finset.mem_union_right _ m)
            refine ⟨aMid, rMid, aNext, ptL.insert a row, ptR, hmid, hnext,
              (Finmap.lookup_insert_of_ne _ haNotMid.symm).trans hrdMid, hrMid1, ?_,
              rows_disjoint_insert_left hdisLR (fun m => haNotR (Finmap.mem_keys.mpr m)), ?_, hR⟩
            · rw [← rows_insert_union (fun m => haNotR (Finmap.mem_keys.mpr m)), ← hpart]
              apply Finmap.ext_lookup; intro i
              by_cases hia : i = a
              · subst hia; simp [haNotMid]
              · by_cases him : i = aMid
                · subst him; simp [haNotMid.symm]
                · simp [Finmap.lookup_insert_of_ne _ hia, Finmap.lookup_insert_of_ne _ him]
            · cases hk0 : (b :: bs).take (k + 1) with
              | nil => have := congrArg List.length hk0; simp at this
              | cons b0 bs0 =>
                have hb0 : b0 = b := by
                  have h1 : ((b :: bs).take (k + 1)).head? = some b := by simp
                  rw [hk0] at h1; exact Option.some.inj h1
                subst hb0
                cases hq0 : (q :: qs).take (k + 1) with
                | nil => have := congrArg List.length hq0; simp at this
                | cons q0 qs0 =>
                  simp only [List.take_succ_cons, hk0, hq0]
                  refine ⟨rfl, ?_, row, ptL, rfl, haNotL, r0, r1, rhi, hk0 ▸ hq0 ▸ hL⟩
                  intro hm; apply hnm
                  exact List.take_subset (k + 1) (b0 :: bs) (hk0 ▸ hm)

end PtOwned

/-! ### 2. Chunk Doubly-Linked Lists (`ChunkDLL12`) & Chunk-Tree Rep (`ChunkTreeRep12`) -/

section ChunkStructures

/-- A non-empty physical chunk entry with its chunk record address and ordered points. -/
structure ChunkEntry where
  addr : ℕ
  pts : List Point
  ne : pts ≠ []

def ChunkEntry.first (e : ChunkEntry) : Point := e.pts.head e.ne
def ChunkEntry.last (e : ChunkEntry) : Point := e.pts.getLast e.ne
def ChunkEntry.key (e : ChunkEntry) : ℝ := e.last.1

theorem ChunkEntry.first_eq_cons (e : ChunkEntry) {p : Point} {ps : List Point} (h : e.pts = p :: ps) :
    e.first = p := by
  simp [ChunkEntry.first, h]

theorem ChunkEntry.last_eq_getLastD (e : ChunkEntry) {p : Point} {ps : List Point} (h : e.pts = p :: ps) :
    e.last = (p :: ps).getLastD p := by
  simp only [ChunkEntry.last, List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil p ps)]
  congr 1

/-- Single chunk record invariant in `chRow : Fin 12 → Word` with owned point list `ptRows`:
`[0] = .scalar e.last.1`, `[1] = ptHead`, `[2] = .ptr (tkAddr (tag e.first))`,
`[3] = .ptr (tkAddr (tag e.last))`, `[4] = prevW`, `[5] = nextW`, `[6..11] = .nil`. -/
def ChunkNode12 (tkAddr : ℕ → ℕ) (tag : Point → ℕ) (ptRows : Rows 12)
    (chRow : Fin 12 → Word) (prevW nextW : Word) (e : ChunkEntry) : Prop :=
  chRow 0 = .scalar e.key ∧
  (∃ ptHead ptTail ptAddrs, chRow 1 = ptHead ∧ PtListOwned12 tkAddr tag ptRows ptAddrs ptHead ptTail e.pts) ∧
  chRow 2 = .ptr (tkAddr (tag e.first)) ∧
  chRow 3 = .ptr (tkAddr (tag e.last)) ∧
  chRow 4 = prevW ∧
  chRow 5 = nextW ∧
  (∀ j : Fin 6, chRow (Fin.natAdd 6 j) = .nil)

/-- Exact doubly-linked list of chunks in `chRows ∪ ptRows : Rows 12`, with exterior
left boundary link `leftW` (on first chunk's `[4]`) and right boundary link `rightW`
(on last chunk's `[5]`). Empty iff `headW = .nil ∧ tailW = .nil`. -/
def ChunkDLL12 (tkAddr : ℕ → ℕ) (tag : Point → ℕ) (chRows ptRows : Rows 12) :
    Word → Word → Word → Word → List ChunkEntry → Prop
  | _, _, headW, tailW, [] => chRows = ∅ ∧ ptRows = ∅ ∧ headW = .nil ∧ tailW = .nil
  | leftW, rightW, headW, tailW, [e] =>
    headW = .ptr e.addr ∧ tailW = .ptr e.addr ∧
    ∃ row, chRows = Finmap.singleton e.addr row ∧
      ChunkNode12 tkAddr tag ptRows row leftW rightW e
  | leftW, rightW, headW, tailW, e :: e2 :: rest =>
    headW = .ptr e.addr ∧ e.addr ∉ (e2 :: rest).map ChunkEntry.addr ∧
    ∃ row chRest pt1 ptRest,
      chRows = chRest.insert e.addr row ∧ e.addr ∉ chRest.keys ∧
      ptRows = pt1 ∪ ptRest ∧ pt1.Disjoint ptRest ∧
      ChunkNode12 tkAddr tag pt1 row leftW (.ptr e2.addr) e ∧
      ChunkDLL12 tkAddr tag chRest ptRest (.ptr e.addr) rightW (.ptr e2.addr) tailW (e2 :: rest)

theorem ChunkDLL12.keys_eq {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es) :
    chRows.keys = (es.map ChunkEntry.addr).toFinset ∧
    (es.map ChunkEntry.addr).Nodup ∧
    ptRows.keys.card = totalPts (es.map ChunkEntry.pts) := by
  induction es generalizing chRows ptRows leftW headW with
  | nil => obtain ⟨rfl, rfl, _, _⟩ := h; simp
  | cons e rest ih =>
    cases rest with
    | nil =>
      obtain ⟨_, _, row, rfl, _, ⟨_, _, _, _, hpt⟩, _⟩ := h
      refine ⟨by ext x; simp, by simp, ?_⟩
      simpa [totalPts_cons] using hpt.card_eq
    | cons e2 rs =>
      obtain ⟨_, hnm, row, chRest, pt1, ptRest, rfl, _, rfl, hdisPt, ⟨_, ⟨_, _, _, _, hpt1⟩, _⟩, htail⟩ := h
      obtain ⟨hkR, hndR, hcardR⟩ := ih htail
      refine ⟨?_, List.nodup_cons.mpr ⟨hnm, hndR⟩, ?_⟩
      · ext x
        rw [Finmap.mem_keys, Finmap.mem_insert, ← Finmap.mem_keys, hkR]
        simp
      · rw [rows_union_card hdisPt, hpt1.card_eq, hcardR]; rfl

theorem ChunkDLL12.ch_card {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es) :
    chRows.keys.card = es.length := by
  obtain ⟨hk, hnd, _⟩ := h.keys_eq
  rw [hk, List.toFinset_card_of_nodup hnd, List.length_map]

theorem ChunkDLL12.len_le_totalPts (es : List ChunkEntry) :
    es.length ≤ totalPts (es.map ChunkEntry.pts) := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    have hpos : 1 ≤ e.pts.length := Nat.pos_of_ne_zero (fun hz => e.ne (List.length_eq_zero_iff.mp hz))
    rw [List.length_cons, List.map_cons, totalPts_cons]; omega

theorem ChunkDLL12.ends {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es) :
    (es = [] ∧ chRows = ∅ ∧ ptRows = ∅ ∧ headW = .nil ∧ tailW = .nil) ∨
    (∃ eH rH eT rT, es.head? = some eH ∧ es.getLast? = some eT ∧
      headW = .ptr eH.addr ∧ tailW = .ptr eT.addr ∧
      chRows.lookup eH.addr = some rH ∧ rH 2 = .ptr (tkAddr (tag eH.first)) ∧ rH 4 = leftW ∧
      chRows.lookup eT.addr = some rT ∧ rT 3 = .ptr (tkAddr (tag eT.last)) ∧ rT 5 = rightW ∧
      eT.addr ∈ es.map ChunkEntry.addr) := by
  induction es generalizing chRows ptRows leftW headW with
  | nil => obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    cases rest with
    | nil =>
      obtain ⟨rfl, rfl, row, rfl, _, _, r2, r3, r4, r5, _⟩ := h
      exact .inr ⟨e, row, e, row, rfl, rfl, rfl, rfl, by simp, r2, r4, by simp, r3, r5, .head _⟩
    | cons e2 rs =>
      obtain ⟨rfl, hnm, row, chRest, pt1, ptRest, rfl, _, rfl, _, ⟨_, _, r2, _, r4, _, _⟩, htail⟩ := h
      rcases ih htail with ⟨habs, _⟩ | ⟨_, _, eT, rT, _, hlast, _, rfl, _, _, _, rdT, rT3, rT5, htMem⟩
      · cases habs
      · have hne : eT.addr ≠ e.addr := fun eq => hnm (eq ▸ htMem)
        refine .inr ⟨e, row, eT, rT, rfl, by simpa using hlast, rfl, rfl,
          Finmap.lookup_insert _, r2, r4,
          (Finmap.lookup_insert_of_ne _ hne).trans rdT, rT3, rT5, .tail _ htMem⟩

theorem ChunkDLL12.table {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es)
    {key : Word → ℝ} (hkey : ∀ e ∈ es, key (.ptr e.addr) = e.key) :
    Table (Barrier.projectN 8 chRows) (es.map ChunkEntry.addr).toFinset key := by
  induction es generalizing chRows ptRows leftW headW with
  | nil => intro a ha; simp at ha
  | cons e rest ih =>
    cases rest with
    | nil =>
      obtain ⟨_, _, row, rfl, r0, _⟩ := h
      intro a ha; simp at ha; subst ha
      refine ⟨Barrier.projectRow 8 row, by simp [Barrier.projectN_lookup], ?_⟩
      simp [Barrier.projectRow, r0, hkey e (.head _)]
    | cons e2 rs =>
      obtain ⟨_, _, row, chRest, pt1, ptRest, rfl, haNot, rfl, _, ⟨r0, _⟩, htail⟩ := h
      have htabR := ih htail (fun x hx => hkey x (.tail _ hx))
      intro a ha
      rw [List.map_cons, List.toFinset_cons, Finset.mem_insert] at ha
      rcases ha with rfl | haR
      · refine ⟨Barrier.projectRow 8 row, by simp [Barrier.projectN_lookup], ?_⟩
        simp [Barrier.projectRow, r0, hkey e (.head _)]
      · obtain ⟨w, rd, h0⟩ := htabR a haR
        obtain ⟨hkR, _, _⟩ := htail.keys_eq
        have hne : a ≠ e.addr := fun eq => haNot (eq ▸ hkR.symm ▸ haR)
        refine ⟨w, ?_, h0⟩
        rw [Barrier.projectN_lookup, Finmap.lookup_insert_of_ne _ hne, ← Barrier.projectN_lookup]
        exact rd

theorem ChunkDLL12.closed4_ptrs {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    {tkKeys : Finset ℕ}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es)
    (htk : ∀ e ∈ es, ∀ p ∈ e.pts, tkAddr (tag p) ∈ tkKeys) :
    Closed4 (chRows.keys ∪ ptRows.keys ∪ tkKeys) chRows ∧
    Closed4 (chRows.keys ∪ ptRows.keys ∪ tkKeys) ptRows ∧
    ExtraNil4 ptRows := by
  induction es generalizing chRows ptRows leftW headW with
  | nil =>
    obtain ⟨rfl, rfl, _, _⟩ := h
    exact ⟨fun _ _ rd => by simp at rd, fun _ _ rd => by simp at rd, fun _ _ rd => by simp at rd⟩
  | cons e rest ih =>
    have hfirstIn : tkAddr (tag e.first) ∈ tkKeys := htk e (.head _) e.first (List.head_mem e.ne)
    have hlastIn : tkAddr (tag e.last) ∈ tkKeys := htk e (.head _) e.last (List.getLast_mem e.ne)
    cases rest with
    | nil =>
      obtain ⟨_, _, row, rfl, r0, ⟨ptHead, ptTail, ptAddrs, r1, hpt⟩, r2, r3, _⟩ := h
      obtain ⟨hcPt, hePt⟩ := hpt.closed4 (htk e (.head _))
      refine ⟨fun i r rd f a hptr => ?_, fun i r rd f a hptr => ?_, hePt⟩
      · obtain ⟨rfl, hrEq⟩ := rows_singleton_lookup_some rd; rw [hrEq] at hptr
        fin_cases f
        · change row 0 = .ptr a at hptr; rw [r0] at hptr; cases hptr
        · change row 1 = .ptr a at hptr; rw [r1] at hptr
          rcases hpt.ends with ⟨_, _, _, hhn, _⟩ | ⟨aH, _, _, _, _, _, hhp, _, _, _, rdH, _⟩
          · rw [hhn] at hptr; cases hptr
          · rw [hhp] at hptr; obtain rfl := Word.ptr.inj hptr
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdH)))
        · change row 2 = .ptr a at hptr; rw [r2] at hptr; obtain rfl := Word.ptr.inj hptr
          exact Finset.mem_union_right _ hfirstIn
        · change row 3 = .ptr a at hptr; rw [r3] at hptr; obtain rfl := Word.ptr.inj hptr
          exact Finset.mem_union_right _ hlastIn
      · rcases Finset.mem_union.mp (hcPt i r rd f a hptr) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
        · exact Finset.mem_union_right _ h2
    | cons e2 rs =>
      obtain ⟨_, _, row, chRest, pt1, ptRest, rfl, _, rfl, _,
        ⟨r0, ⟨ptHead, ptTail, ptAddrs, r1, hpt1⟩, r2, r3, _⟩, htail⟩ := h
      obtain ⟨hcChR, hcPtR, hePtR⟩ := ih htail (fun x hx => htk x (.tail _ hx))
      obtain ⟨hcPt1, hePt1⟩ := hpt1.closed4 (htk e (.head _))
      have hLiftCh : chRest.keys ∪ ptRest.keys ∪ tkKeys ⊆
          (chRest.insert e.addr row).keys ∪ (pt1 ∪ ptRest).keys ∪ tkKeys := by
        intro x hx
        rcases Finset.mem_union.mp hx with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Finmap.mem_keys, Finmap.mem_keys.mp h1]))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [Finmap.keys_union]; exact Finset.mem_union_right _ h2))
        · exact Finset.mem_union_right _ h3
      refine ⟨fun i r rd f a hptr => ?_, fun i r rd f a hptr => ?_, fun i r rd j => ?_⟩
      · by_cases hi : i = e.addr
        · subst hi; rw [Finmap.lookup_insert] at rd; obtain rfl := Option.some.inj rd
          fin_cases f
          · change row 0 = .ptr a at hptr; rw [r0] at hptr; cases hptr
          · change row 1 = .ptr a at hptr; rw [r1] at hptr
            rcases hpt1.ends with ⟨_, _, _, hhn, _⟩ | ⟨aH, _, _, _, _, _, hhp, _, _, _, rdH, _⟩
            · rw [hhn] at hptr; cases hptr
            · rw [hhp] at hptr; obtain rfl := Word.ptr.inj hptr
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (by rw [Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdH))))
          · change row 2 = .ptr a at hptr; rw [r2] at hptr; obtain rfl := Word.ptr.inj hptr
            exact Finset.mem_union_right _ hfirstIn
          · change row 3 = .ptr a at hptr; rw [r3] at hptr; obtain rfl := Word.ptr.inj hptr
            exact Finset.mem_union_right _ hlastIn
        · rw [Finmap.lookup_insert_of_ne _ hi] at rd
          exact hLiftCh (hcChR i r rd f a hptr)
      · by_cases hi : i ∈ pt1
        · rw [Finmap.lookup_union_left hi] at rd
          rcases Finset.mem_union.mp (hcPt1 i r rd f a hptr) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by rw [Finmap.keys_union]; exact Finset.mem_union_left _ h1))
          · exact Finset.mem_union_right _ h2
        · rw [Finmap.lookup_union_right hi] at rd
          exact hLiftCh (hcPtR i r rd f a hptr)
      · by_cases hi : i ∈ pt1
        · rw [Finmap.lookup_union_left hi] at rd; exact hePt1 i r rd j
        · rw [Finmap.lookup_union_right hi] at rd; exact hePtR i r rd j

theorem ChunkDLL12.closed10 {tkAddr tag chRows ptRows headW tailW es} {tkKeys : Finset ℕ}
    (h : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil headW tailW es)
    (htk : ∀ e ∈ es, ∀ p ∈ e.pts, tkAddr (tag p) ∈ tkKeys) :
    Closed10 (chRows.keys ∪ ptRows.keys ∪ tkKeys) chRows ∧
    Closed10 (chRows.keys ∪ ptRows.keys ∪ tkKeys) ptRows := by
  obtain ⟨hcCh4, hcPt4, hePt⟩ := h.closed4_ptrs htk
  have hcPt10 : Closed10 (chRows.keys ∪ ptRows.keys ∪ tkKeys) ptRows := extraNil4_closed10 hcPt4 hePt
  have h45 : ∀ {leftW rightW hW tW} {chR ptR : Rows 12} {es' : List ChunkEntry},
      ChunkDLL12 tkAddr tag chR ptR leftW rightW hW tW es' →
      (∀ a, leftW = .ptr a → a ∈ chRows.keys) →
      (∀ a, rightW = .ptr a → a ∈ chRows.keys) →
      chR.keys ⊆ chRows.keys →
      ∀ i row, chR.lookup i = some row →
        (∀ a, row 4 = .ptr a → a ∈ chRows.keys) ∧
        (∀ a, row 5 = .ptr a → a ∈ chRows.keys) ∧
        (∀ j : Fin 6, row (Fin.natAdd 6 j) = .nil) := by
    intro leftW rightW hW tW chR ptR es' hdll hL hR hsub
    induction es' generalizing leftW hW chR ptR with
    | nil => obtain ⟨rfl, _⟩ := hdll; intro _ _ rd; simp at rd
    | cons e rest ih =>
      cases rest with
      | nil =>
        obtain ⟨_, _, r0, rfl, _, _, _, _, f4, f5, fhi⟩ := hdll
        intro i row rd; obtain ⟨rfl, rfl⟩ := rows_singleton_lookup_some rd
        exact ⟨fun a ha => hL a (f4.symm.trans ha), fun a ha => hR a (f5.symm.trans ha), fhi⟩
      | cons e2 rs =>
        obtain ⟨_, _, r0, chRest, pt1, ptRest, rfl, _, rfl, _, ⟨_, _, _, _, f4, f5, fhi⟩, htail⟩ := hdll
        have heMem : e.addr ∈ chRows.keys := hsub (by simp [Finmap.mem_keys])
        have hsubR : chRest.keys ⊆ chRows.keys := fun x hx => hsub (by simp [Finmap.mem_keys, Finmap.mem_keys.mp hx])
        obtain ⟨hkR, _, _⟩ := htail.keys_eq
        have he2Mem : e2.addr ∈ chRows.keys := hsubR (hkR.symm ▸ List.mem_toFinset.mpr (.head _))
        intro i row rd
        by_cases hi : i = e.addr
        · subst hi; rw [Finmap.lookup_insert] at rd; obtain rfl := Option.some.inj rd
          exact ⟨fun a ha => hL a (f4.symm.trans ha),
            fun a ha => by rw [f5] at ha; obtain rfl := Word.ptr.inj ha; exact he2Mem, fhi⟩
        · rw [Finmap.lookup_insert_of_ne _ hi] at rd
          exact ih htail (fun a ha => by obtain rfl := Word.ptr.inj ha; exact heMem) hsubR i row rd
  have h45All := h45 h (fun _ ha => by cases ha) (fun _ ha => by cases ha) (Finset.Subset.refl _)
  refine ⟨fun i row rd f a hptr => ?_, hcPt10⟩
  by_cases hlt : f.val < 4
  · exact hcCh4 i row rd ⟨f.val, hlt⟩ a hptr
  · obtain ⟨h4, h5, hhi⟩ := h45All i row rd
    by_cases h4eq : f.val = 4
    · have hf : Fin.castAdd 2 f = (4 : Fin 12) := by ext; simp [h4eq]
      rw [hf] at hptr; exact Finset.mem_union_left _ (Finset.mem_union_left _ (h4 a hptr))
    · by_cases h5eq : f.val = 5
      · have hf : Fin.castAdd 2 f = (5 : Fin 12) := by ext; simp [h5eq]
        rw [hf] at hptr; exact Finset.mem_union_left _ (Finset.mem_union_left _ (h5 a hptr))
      · have hge6 : 6 ≤ f.val := by omega
        have hlt6 : f.val - 6 < 6 := by omega
        have hf : Fin.castAdd 2 f = Fin.natAdd 6 ⟨f.val - 6, hlt6⟩ := by ext; simp; omega
        rw [hf, hhi ⟨f.val - 6, hlt6⟩] at hptr; cases hptr

theorem ChunkDLL12.slice_self {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es)
    (hdisCP : chRows.Disjoint ptRows)
    (hstop : ∀ a, rightW = .ptr a → a ∉ chRows.keys) :
    ChunkSlice12 tkAddr tag (chRows ∪ ptRows) rightW
      (if es = [] then rightW else headW) (es.map ChunkEntry.pts) := by
  induction es generalizing chRows ptRows leftW headW with
  | nil => simp [ChunkSlice12]
  | cons e rest ih =>
    rw [ite_eq_right (List.cons_ne_nil e rest)]
    cases hpts : e.pts with
    | nil => exact False.elim (e.ne hpts)
    | cons p ps =>
      have hfirst : e.first = p := e.first_eq_cons hpts
      have hlast : e.last = (p :: ps).getLastD p := e.last_eq_getLastD hpts
      cases rest with
      | nil =>
        obtain ⟨rfl, _, row, rfl, _, ⟨ptHead, ptTail, ptAddrs, r1, hpt⟩, r2, r3, _, r5, _⟩ := h
        have hneStop : Word.ptr e.addr ≠ rightW := fun eq => hstop e.addr eq.symm (by simp)
        have hlk : (Finmap.singleton e.addr row ∪ ptRows).lookup e.addr = some row := by
          rw [Finmap.lookup_union_left (rows_singleton_mem.mpr rfl), Finmap.lookup_singleton_eq]
        have hptL : PointList12 tkAddr tag (Finmap.singleton e.addr row ∪ ptRows) ptHead (p :: ps) := by
          refine (hpts ▸ hpt.pointList12_self).mono fun i r rd => ?_
          have hmP : i ∈ ptRows := Finmap.mem_of_lookup_eq_some rd
          have hnC : i ∉ Finmap.singleton e.addr row := fun m => hdisCP i m hmP
          rw [Finmap.lookup_union_right hnC, rd]
        exact ⟨e.addr, row, ptHead, rightW, p, ps, rfl, hneStop, hlk, hpts, r1,
          hfirst ▸ r2, hlast ▸ r3, r5, hptL, rfl⟩
      | cons e2 rs =>
        obtain ⟨rfl, _, row, chRest, pt1, ptRest, rfl, haNot, rfl, hdisPt,
          ⟨_, ⟨ptHead, ptTail, ptAddrs, r1, hpt1⟩, r2, r3, _, r5, _⟩, htail⟩ := h
        have hneStop : Word.ptr e.addr ≠ rightW := fun eq =>
          hstop e.addr eq.symm (Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl)))
        have hlk : (chRest.insert e.addr row ∪ (pt1 ∪ ptRest)).lookup e.addr = some row := by
          rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
        have hdisRest : chRest.Disjoint ptRest := fun i h1 h2 =>
          hdisCP i (Finmap.mem_insert.mpr (.inr h1)) (Finmap.mem_union.mpr (.inr h2))
        have hstopRest : ∀ a, rightW = .ptr a → a ∉ chRest.keys := fun a ha m =>
          hstop a ha (by simp [Finmap.mem_keys, Finmap.mem_keys.mp m])
        have hptL : PointList12 tkAddr tag (chRest.insert e.addr row ∪ (pt1 ∪ ptRest)) ptHead (p :: ps) := by
          refine (hpts ▸ hpt1.pointList12_self).mono fun i r rd => ?_
          have hmP : i ∈ pt1 := Finmap.mem_of_lookup_eq_some rd
          have hnC : i ∉ chRest.insert e.addr row := fun m => hdisCP i m (Finmap.mem_union.mpr (.inl hmP))
          rw [Finmap.lookup_union_right hnC, Finmap.lookup_union_left hmP, rd]
        have htailSlice := ih htail hdisRest hstopRest
        rw [ite_eq_right (List.cons_ne_nil e2 rs)] at htailSlice
        have hsub : ∀ i r, (chRest ∪ ptRest).lookup i = some r →
            (chRest.insert e.addr row ∪ (pt1 ∪ ptRest)).lookup i = some r := by
          intro i r rd
          by_cases hmC : i ∈ chRest
          · have hne : i ≠ e.addr := fun eq => haNot (eq ▸ Finmap.mem_keys.mpr hmC)
            rw [Finmap.lookup_union_left hmC] at rd
            rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hmC)), Finmap.lookup_insert_of_ne _ hne, rd]
          · rw [Finmap.lookup_union_right hmC] at rd
            have hmP : i ∈ ptRest := Finmap.mem_of_lookup_eq_some rd
            have hnC2 : i ∉ chRest.insert e.addr row := fun m => hdisCP i m (Finmap.mem_union.mpr (.inr hmP))
            have hnP1 : i ∉ pt1 := fun m => hdisPt i m hmP
            rw [Finmap.lookup_union_right hnC2, Finmap.lookup_union_right hnP1, rd]
        exact ⟨e.addr, row, ptHead, .ptr e2.addr, p, ps, rfl, hneStop, hlk, hpts, r1,
          hfirst ▸ r2, hlast ▸ r3, r5, hptL, htailSlice.mono hsub⟩

theorem ChunkDLL12.slice {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    {frame : Rows 12}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es)
    (hdisCP : chRows.Disjoint ptRows)
    (hstop : ∀ a, rightW = .ptr a → a ∉ chRows.keys) :
    ChunkSlice12 tkAddr tag ((chRows ∪ ptRows) ∪ frame) rightW
      (if es = [] then rightW else headW) (es.map ChunkEntry.pts) :=
  (h.slice_self hdisCP hstop).mono fun _ _ rd => by
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]

/-- Append one fresh chunk record `(e, ptNew)` onto the tail of a `ChunkDLL12`
whose exterior boundaries are `.nil` (or any `leftW` when `es ≠ []`). -/
theorem ChunkDLL12.snoc {tkAddr tag chRows ptRows headW tailW es}
    {e : ChunkEntry} {row : Fin 12 → Word} {ptNew : Rows 12}
    (h : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil headW tailW es)
    (hFreshCh : e.addr ∉ chRows.keys) (hdisPt : ptRows.Disjoint ptNew)
    (hnode : ChunkNode12 tkAddr tag ptNew row tailW .nil e) :
    match tailW with
    | .ptr tPtr =>
      ∃ tRow, chRows.lookup tPtr = some tRow ∧
        ChunkDLL12 tkAddr tag
          ((chRows.insert e.addr row).insert tPtr (Function.update tRow 5 (.ptr e.addr)))
          (ptRows ∪ ptNew) .nil .nil headW (.ptr e.addr) (es ++ [e])
    | _ =>
      es = [] ∧ chRows = ∅ ∧ ptRows = ∅ ∧ headW = .nil ∧ tailW = .nil ∧
        ChunkDLL12 tkAddr tag (Finmap.singleton e.addr row) ptNew .nil .nil (.ptr e.addr) (.ptr e.addr) [e] := by
  have hgen : ∀ (leftW : Word) (chR ptR : Rows 12) (hW : Word) (xs : List ChunkEntry),
      (xs = [] → leftW = .nil) →
      ChunkDLL12 tkAddr tag chR ptR leftW .nil hW tailW xs →
      e.addr ∉ chR.keys → ptR.Disjoint ptNew →
      match tailW with
      | .ptr tPtr =>
        ∃ tRow, chR.lookup tPtr = some tRow ∧
          ChunkDLL12 tkAddr tag
            ((chR.insert e.addr row).insert tPtr (Function.update tRow 5 (.ptr e.addr)))
            (ptR ∪ ptNew) leftW .nil hW (.ptr e.addr) (xs ++ [e])
      | _ =>
        xs = [] ∧ chR = ∅ ∧ ptR = ∅ ∧ hW = .nil ∧ tailW = .nil ∧
          ChunkDLL12 tkAddr tag (Finmap.singleton e.addr row) ptNew leftW .nil (.ptr e.addr) (.ptr e.addr) [e] := by
    intro leftW chR ptR hW xs hleft hdll hFr hDis
    induction xs generalizing leftW chR ptR hW with
    | nil =>
      obtain rfl := hleft rfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hdll
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, row, rfl, hnode⟩
    | cons a rest ih =>
      cases rest with
      | nil =>
        obtain ⟨rfl, rfl, r0, rfl, f0, f1, f2, f3, f4, f5, fhi⟩ := hdll
        have hne : a.addr ≠ e.addr := fun eq => hFr (by simp [eq])
        refine ⟨r0, by simp, rfl, by simp [hne], Function.update r0 5 (.ptr e.addr), Finmap.singleton e.addr row,
          ptR, ptNew, ?_, by simp [hne], rfl, hDis,
          ⟨by simp [f0], by simpa using f1, by simp [f2], by simp [f3], by simp [f4], by simp, fun j => by
            have hne5 : Fin.natAdd 6 j ≠ (5 : Fin 12) := by intro h; have := congrArg Fin.val h; simp at this
            rw [Function.update_of_ne hne5, fhi j]⟩,
          rfl, rfl, row, rfl, hnode⟩
        apply Finmap.ext_lookup; intro i
        by_cases hia : i = a.addr
        · subst hia; simp
        · by_cases hie : i = e.addr
          · subst hie; simp [hne.symm]
          · simp [Finmap.lookup_insert_of_ne _ hia, Finmap.lookup_insert_of_ne _ hie,
              rows_singleton_lookup_ne hia, rows_singleton_lookup_ne hie]
      | cons b bs =>
        obtain ⟨rfl, hnm, r0, chRest, pt1, ptRest, rfl, haNot, rfl, hdisP1, hnodeA, htail⟩ := hdll
        have hFreshR : e.addr ∉ chRest.keys := fun m => hFr (by simp [Finmap.mem_keys, Finmap.mem_keys.mp m])
        have hdisP2 : ptRest.Disjoint ptNew := fun i h1 h2 => hDis i (Finmap.mem_union.mpr (.inr h1)) h2
        have hdisP1N : pt1.Disjoint (ptRest ∪ ptNew) :=
          rows_disjoint_union_right.mpr ⟨hdisP1, fun i h1 h2 => hDis i (Finmap.mem_union.mpr (.inl h1)) h2⟩
        have hneAE : a.addr ≠ e.addr := fun eq =>
          hFr (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl)))
        rcases htail.ends with ⟨habs, _⟩ | ⟨_, _, eT, _, _, _, _, rfl, _, _, _, _, _, _, htMem⟩
        · cases habs
        · have hneAT : a.addr ≠ eT.addr := fun eq => hnm (eq ▸ htMem)
          obtain ⟨tRow, rdT, hrec⟩ := ih (.ptr a.addr) chRest ptRest (.ptr b.addr) (fun h => by cases h) htail hFreshR hdisP2
          refine ⟨tRow, (Finmap.lookup_insert_of_ne _ hneAT.symm).trans rdT, rfl, ?_, r0,
            (chRest.insert e.addr row).insert eT.addr (Function.update tRow 5 (.ptr e.addr)),
            pt1, ptRest ∪ ptNew, ?_, ?_, rows_union_assoc pt1 ptRest ptNew, hdisP1N, hnodeA, hrec⟩
          · intro hm
            have hm' : a.addr ∈ ((b :: bs) ++ [e]).map ChunkEntry.addr := hm
            rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hm'
            rcases hm' with h1 | h2
            · exact hnm h1
            · exact hneAE h2
          · apply Finmap.ext_lookup; intro i
            by_cases hia : i = a.addr
            · subst hia; simp [hneAE, hneAT]
            · by_cases hit : i = eT.addr
              · subst hit; simp [hneAT.symm]
              · by_cases hie : i = e.addr
                · subst hie; simp [hneAE.symm, Finmap.lookup_insert_of_ne _ hit]
                · simp [Finmap.lookup_insert_of_ne _ hia, Finmap.lookup_insert_of_ne _ hit,
                    Finmap.lookup_insert_of_ne _ hie]
          · intro hm
            have h1 := Finmap.mem_keys.mp hm
            rcases Finmap.mem_insert.mp h1 with hEq | hRest
            · exact hneAT hEq
            · rcases Finmap.mem_insert.mp hRest with hEq2 | hRest2
              · exact hneAE hEq2
              · exact haNot (Finmap.mem_keys.mpr hRest2)
  exact hgen .nil chRows ptRows headW es (fun _ => rfl) h hFreshCh hdisPt

/-- Split `ChunkDLL12` along `es = L ++ R`. -/
theorem ChunkDLL12.split_append {tkAddr tag chRows ptRows leftW rightW headW tailW}
    {L R : List ChunkEntry}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW (L ++ R)) :
    let midLeft := Option.elim L.getLast? leftW (fun e => .ptr e.addr)
    let midRight := Option.elim R.head? rightW (fun e => .ptr e.addr)
    ∃ chL chR ptL ptR headL tailL headR tailR,
      chRows = chL ∪ chR ∧ chL.Disjoint chR ∧
      ptRows = ptL ∪ ptR ∧ ptL.Disjoint ptR ∧
      ChunkDLL12 tkAddr tag chL ptL leftW midRight headL tailL L ∧
      ChunkDLL12 tkAddr tag chR ptR midLeft rightW headR tailR R ∧
      (L = [] → headW = headR ∧ tailW = tailR) ∧
      (R = [] → headW = headL ∧ tailW = tailL) ∧
      (L ≠ [] → R ≠ [] → headW = headL ∧ tailW = tailR) := by
  induction L generalizing chRows ptRows leftW headW with
  | nil =>
    refine ⟨∅, chRows, ∅, ptRows, .nil, .nil, headW, tailW,
      by simp, fun _ h _ => Finmap.notMem_empty h, by simp, fun _ h _ => Finmap.notMem_empty h,
      ⟨rfl, rfl, rfl, rfl⟩, h, fun _ => ⟨rfl, rfl⟩, ?_, fun h => (h rfl).elim⟩
    intro hr; subst hr; obtain ⟨_, _, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cons e L' ih =>
    cases L' with
    | nil =>
      cases R with
      | nil =>
        refine ⟨chRows, ∅, ptRows, ∅, headW, tailW, .nil, .nil,
          by simp, fun _ _ h => Finmap.notMem_empty h, by simp, fun _ _ h => Finmap.notMem_empty h,
          h, ⟨rfl, rfl, rfl, rfl⟩, (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), (fun _ h => (h rfl).elim)⟩
      | cons r0 rs =>
        obtain ⟨rfl, hnm, row, chRest, pt1, ptRest, rfl, haNot, rfl, hdisPt, hnode, htail⟩ := h
        refine ⟨Finmap.singleton e.addr row, chRest, pt1, ptRest, .ptr e.addr, .ptr e.addr, .ptr r0.addr, tailW,
          ?_, ?_, rfl, hdisPt, ⟨rfl, rfl, row, rfl, hnode⟩, htail,
          (fun h => by cases h), (fun h => by cases h), (fun _ _ => ⟨rfl, rfl⟩)⟩
        · apply Finmap.ext_lookup; intro i
          by_cases hi : i = e.addr
          · subst hi; simp
          · have hnS : i ∉ (Finmap.singleton e.addr row : Rows 12) := fun m => hi (rows_singleton_mem.mp m)
            rw [Finmap.lookup_insert_of_ne _ hi, Finmap.lookup_union_right hnS]
        · intro i h1 h2; obtain rfl := rows_singleton_mem.mp h1; exact haNot (Finmap.mem_keys.mpr h2)
    | cons e2 L'' =>
      obtain ⟨rfl, hnm, row, chRest, pt1, ptRest, rfl, haNot, rfl, hdisPt, hnode, htail⟩ := h
      obtain ⟨chL, chR, ptL, ptR, headL, tailL, headR, tailR,
        hchEq, hdisCR, hptEq, hdisPR, hL, hR, hLnil, hRnil, hboth⟩ := ih htail
      have hneL' : e2 :: L'' ≠ [] := List.cons_ne_nil _ _
      have hheadL : headL = .ptr e2.addr := by
        cases R with
        | nil => exact (hRnil rfl).1.symm
        | cons _ _ => exact (hboth hneL' (List.cons_ne_nil _ _)).1.symm
      have haNotLR : e.addr ∉ (chL ∪ chR).keys := hchEq ▸ haNot
      have haNotL : e.addr ∉ chL.keys := fun m => haNotLR (by rw [Finmap.keys_union]; exact Finset.mem_union_left _ m)
      have haNotR : e.addr ∉ chR.keys := fun m => haNotLR (by rw [Finmap.keys_union]; exact Finset.mem_union_right _ m)
      have hdisP1L : pt1.Disjoint ptL := fun i h1 h2 => hdisPt i h1 (hptEq ▸ Finmap.mem_union.mpr (.inl h2))
      have hdisP1R : pt1.Disjoint ptR := fun i h1 h2 => hdisPt i h1 (hptEq ▸ Finmap.mem_union.mpr (.inr h2))
      have hmidL : Option.elim (e :: e2 :: L'').getLast? leftW (fun x => Word.ptr x.addr) =
          Option.elim (e2 :: L'').getLast? (.ptr e.addr) (fun x => Word.ptr x.addr) := by
        have hgl : (e2 :: L'').getLast? = some ((e2 :: L'').getLast hneL') := List.getLast?_eq_some_getLast hneL'
        have hgl2 : (e :: e2 :: L'').getLast? = (e2 :: L'').getLast? := by simp
        rw [hgl2, hgl]; rfl
      refine ⟨chL.insert e.addr row, chR, pt1 ∪ ptL, ptR, .ptr e.addr, tailL, headR, tailR,
        ?_, rows_disjoint_insert_left hdisCR (fun m => haNotR (Finmap.mem_keys.mpr m)),
        by rw [hptEq, rows_union_assoc], rows_disjoint_union_left.mpr ⟨hdisP1R, hdisPR⟩,
        ⟨rfl, ?_, row, chL, pt1, ptL, rfl, haNotL, rfl, hdisP1L, hnode, hheadL ▸ hL⟩,
        hmidL ▸ hR, (fun h => by cases h), ?_, ?_⟩
      · rw [hchEq, rows_insert_union (fun m => haNotR (Finmap.mem_keys.mpr m))]
      · intro hm; apply hnm
        have hm' : e.addr ∈ ((e2 :: L'') ++ R).map ChunkEntry.addr := by
          rw [List.map_append]; exact List.mem_append_left _ hm
        exact hm'
      · intro hr; subst hr; exact ⟨rfl, (hRnil rfl).2⟩
      · intro _ hr; exact ⟨rfl, (hboth hneL' hr).2⟩

/-- Concatenate two disjoint `ChunkDLL12`s whose meeting boundaries already point at each other. -/
theorem ChunkDLL12.join_append {tkAddr tag chL chR ptL ptR leftW rightW headL tailL headR tailR}
    {L R : List ChunkEntry}
    (hdisC : chL.Disjoint chR) (hdisP : ptL.Disjoint ptR)
    (hL : ChunkDLL12 tkAddr tag chL ptL leftW (Option.elim R.head? rightW (fun e => .ptr e.addr)) headL tailL L)
    (hR : ChunkDLL12 tkAddr tag chR ptR (Option.elim L.getLast? leftW (fun e => .ptr e.addr)) rightW headR tailR R) :
    let headW := if L = [] then headR else headL
    let tailW := if R = [] then tailL else tailR
    ChunkDLL12 tkAddr tag (chL ∪ chR) (ptL ∪ ptR) leftW rightW headW tailW (L ++ R) := by
  induction L generalizing chL ptL leftW headL with
  | nil =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hL
    cases R with
    | nil => obtain ⟨rfl, rfl, rfl, rfl⟩ := hR; simp [ChunkDLL12]
    | cons _ _ => simpa [ChunkDLL12] using hR
  | cons e L' ih =>
    cases L' with
    | nil =>
      cases R with
      | nil =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hR
        simpa [ChunkDLL12] using hL
      | cons r0 rs =>
        obtain ⟨rfl, rfl, row, rfl, hnode⟩ := hL
        obtain ⟨hkR, _, _⟩ := hR.keys_eq
        have heNotR : e.addr ∉ chR.keys := fun m => hdisC e.addr (rows_singleton_mem.mpr rfl) (Finmap.mem_keys.mp m)
        have hnm : e.addr ∉ (r0 :: rs).map ChunkEntry.addr := fun m => heNotR (hkR.symm ▸ List.mem_toFinset.mpr m)
        rcases hR.ends with ⟨habs, _⟩ | ⟨_, _, _, _, hhdR, _, hheadR, _, _, _, _, _, _, _, _⟩
        · cases habs
        · obtain rfl := Option.some.inj hhdR
          have hchEq : Finmap.singleton e.addr row ∪ chR = chR.insert e.addr row := by
            apply Finmap.ext_lookup; intro i
            by_cases hi : i = e.addr
            · subst hi; simp
            · have hnS : i ∉ (Finmap.singleton e.addr row : Rows 12) := fun m => hi (rows_singleton_mem.mp m)
              rw [Finmap.lookup_union_right hnS, Finmap.lookup_insert_of_ne _ hi]
          rw [hchEq]
          simp only [List.cons_append, List.nil_append, List.cons_ne_nil, ite_false]
          exact ⟨rfl, hnm, row, chR, ptL, ptR, rfl, heNotR, rfl, hdisP, hnode, hheadR ▸ hR⟩
    | cons e2 L'' =>
      obtain ⟨rfl, hnm, row, chRest, pt1, ptRest, rfl, haNot, rfl, hdisPt, hnode, htail⟩ := hL
      have hdisCR : chRest.Disjoint chR := fun i h1 h2 => hdisC i (Finmap.mem_insert.mpr (.inr h1)) h2
      have hdisPR : ptRest.Disjoint ptR := fun i h1 h2 => hdisP i (Finmap.mem_union.mpr (.inr h1)) h2
      have hdisP1 : pt1.Disjoint (ptRest ∪ ptR) :=
        rows_disjoint_union_right.mpr ⟨hdisPt, fun i h1 h2 => hdisP i (Finmap.mem_union.mpr (.inl h1)) h2⟩
      have heNotR : e.addr ∉ chR.keys := fun m => hdisC e.addr (Finmap.mem_insert.mpr (.inl rfl)) (Finmap.mem_keys.mp m)
      have hmidL : Option.elim (e :: e2 :: L'').getLast? leftW (fun x => Word.ptr x.addr) =
          Option.elim (e2 :: L'').getLast? (.ptr e.addr) (fun x => Word.ptr x.addr) := by
        have hgl : (e2 :: L'').getLast? = some ((e2 :: L'').getLast (List.cons_ne_nil e2 L'')) :=
          List.getLast?_eq_some_getLast (List.cons_ne_nil e2 L'')
        have hgl2 : (e :: e2 :: L'').getLast? = (e2 :: L'').getLast? := by simp
        rw [hgl2, hgl]; rfl
      have hrec := ih hdisCR hdisPR htail (hmidL ▸ hR)
      obtain ⟨hkR, _, _⟩ := hR.keys_eq
      have hnmAll : e.addr ∉ ((e2 :: L'') ++ R).map ChunkEntry.addr := by
        rw [List.map_append, List.mem_append]; intro h
        rcases h with h1 | h2
        · exact hnm h1
        · exact heNotR (hkR.symm ▸ List.mem_toFinset.mpr h2)
      have hchEq : chRest.insert e.addr row ∪ chR = (chRest ∪ chR).insert e.addr row :=
        (rows_insert_union (fun m => heNotR (Finmap.mem_keys.mpr m))).symm
      have heNotU : e.addr ∉ (chRest ∪ chR).keys := by rw [Finmap.keys_union]; simp [haNot, heNotR]
      rw [hchEq, rows_union_assoc]
      have htail' : ChunkDLL12 tkAddr tag (chRest ∪ chR) (ptRest ∪ ptR) (.ptr e.addr) rightW (.ptr e2.addr)
          (if R = [] then tailL else tailR) ((e2 :: L'') ++ R) := by
        simpa [List.cons_ne_nil] using hrec
      simp only [List.cons_append, List.cons_ne_nil, ite_false]
      exact ⟨rfl, hnmAll, row, chRest ∪ chR, pt1, ptRest ∪ ptR, rfl, heNotU, rfl, hdisP1, hnode, htail'⟩

/-- Update the right boundary link (`field 5`) on the last chunk of a non-empty `ChunkDLL12`. -/
theorem ChunkDLL12.set_right {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es) (hne : es ≠ [])
    (newRightW : Word) :
    ∃ tPtr tRow, tailW = .ptr tPtr ∧ chRows.lookup tPtr = some tRow ∧
      ChunkDLL12 tkAddr tag (chRows.insert tPtr (Function.update tRow 5 newRightW)) ptRows
        leftW newRightW headW tailW es := by
  induction es generalizing chRows ptRows leftW headW with
  | nil => exact False.elim (hne rfl)
  | cons e rest ih =>
    cases rest with
    | nil =>
      obtain ⟨rfl, rfl, row, rfl, f0, f1, f2, f3, f4, f5, fhi⟩ := h
      refine ⟨e.addr, row, rfl, by simp, rfl, rfl, Function.update row 5 newRightW, ?_,
        by simp [f0], by simpa using f1, by simp [f2], by simp [f3], by simp [f4], by simp, fun j => by
          have hne5 : Fin.natAdd 6 j ≠ (5 : Fin 12) := by intro h; have := congrArg Fin.val h; simp at this
          rw [Function.update_of_ne hne5, fhi j]⟩
      apply Finmap.ext_lookup; intro i
      by_cases hi : i = e.addr
      · subst hi; simp
      · rw [Finmap.lookup_insert_of_ne _ hi, rows_singleton_lookup_ne hi, rows_singleton_lookup_ne hi]
    | cons e2 rs =>
      obtain ⟨rfl, hnm, row, chRest, pt1, ptRest, rfl, haNot, rfl, hdisPt, hnode, htail⟩ := h
      obtain ⟨tPtr, tRow, rfl, rdT, hrec⟩ := ih htail (List.cons_ne_nil e2 rs)
      have hneET : e.addr ≠ tPtr := fun eq => haNot (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdT))
      refine ⟨tPtr, tRow, rfl, (Finmap.lookup_insert_of_ne _ hneET.symm).trans rdT, rfl, hnm, row,
        chRest.insert tPtr (Function.update tRow 5 newRightW), pt1, ptRest, ?_, ?_, rfl, hdisPt, hnode, hrec⟩
      · apply Finmap.ext_lookup; intro i
        by_cases hi : i = e.addr
        · subst hi; simp [hneET]
        · by_cases hit : i = tPtr
          · subst hit; simp [hneET.symm]
          · simp [Finmap.lookup_insert_of_ne _ hi, Finmap.lookup_insert_of_ne _ hit]
      · intro hm; rcases Finmap.mem_insert.mp (Finmap.mem_keys.mp hm) with h1 | h2
        · exact hneET h1
        · exact haNot (Finmap.mem_keys.mpr h2)

/-- Update the left boundary link (`field 4`) on the first chunk of a non-empty `ChunkDLL12`. -/
theorem ChunkDLL12.set_left {tkAddr tag chRows ptRows leftW rightW headW tailW es}
    (h : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es) (hne : es ≠ [])
    (newLeftW : Word) :
    ∃ hPtr hRow, headW = .ptr hPtr ∧ chRows.lookup hPtr = some hRow ∧
      ChunkDLL12 tkAddr tag (chRows.insert hPtr (Function.update hRow 4 newLeftW)) ptRows
        newLeftW rightW headW tailW es := by
  cases es with
  | nil => exact False.elim (hne rfl)
  | cons e rest =>
    cases rest with
    | nil =>
      obtain ⟨rfl, rfl, row, rfl, f0, f1, f2, f3, f4, f5, fhi⟩ := h
      refine ⟨e.addr, row, rfl, by simp, rfl, rfl, Function.update row 4 newLeftW, ?_,
        by simp [f0], by simpa using f1, by simp [f2], by simp [f3], by simp, by simp [f5], fun j => by
          have hne4 : Fin.natAdd 6 j ≠ (4 : Fin 12) := by intro h; have := congrArg Fin.val h; simp at this
          rw [Function.update_of_ne hne4, fhi j]⟩
      apply Finmap.ext_lookup; intro i
      by_cases hi : i = e.addr
      · subst hi; simp
      · rw [Finmap.lookup_insert_of_ne _ hi, rows_singleton_lookup_ne hi, rows_singleton_lookup_ne hi]
    | cons e2 rs =>
      obtain ⟨rfl, hnm, row, chRest, pt1, ptRest, rfl, haNot, rfl, hdisPt,
        ⟨f0, f1, f2, f3, f4, f5, fhi⟩, htail⟩ := h
      refine ⟨e.addr, row, rfl, Finmap.lookup_insert _, rfl, hnm, Function.update row 4 newLeftW,
        chRest, pt1, ptRest, ?_, haNot, rfl, hdisPt,
        ⟨by simp [f0], by simpa using f1, by simp [f2], by simp [f3], by simp, by simp [f5], fun j => by
          have hne4 : Fin.natAdd 6 j ≠ (4 : Fin 12) := by intro h; have := congrArg Fin.val h; simp at this
          rw [Function.update_of_ne hne4, fhi j]⟩, htail⟩
      apply Finmap.ext_lookup; intro i
      by_cases hi : i = e.addr
      · subst hi; simp
      · simp [Finmap.lookup_insert_of_ne _ hi]

/-- Lookup key of a chunk address in `es`. -/
def chKey (es : List ChunkEntry) (w : Word) : ℝ :=
  match es.find? (fun e => decide (Word.ptr e.addr = w)) with
  | some e => e.key
  | none => 0

theorem chKey_of_mem {es : List ChunkEntry} (hnd : (es.map ChunkEntry.addr).Nodup)
    {e : ChunkEntry} (he : e ∈ es) : chKey es (.ptr e.addr) = e.key := by
  induction es with
  | nil => cases he
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hr
    · simp [chKey]
    · have hne : a.addr ≠ e.addr := fun eq => hnd.1 (eq ▸ List.mem_map_of_mem hr)
      simpa [chKey, hne] using ih hnd.2 hr

/-- Physical 12-field chunk-tree representation for a slot's chunk sequence `cs`:
owns disjoint `rbRows ∪ chRows ∪ ptRows` with a balanced `TreeMachine.Tree`
indexed by `ChunkEntry.key = last.1` and matching the exact chunk DLL order. -/
def ChunkTreeRep12 (tkAddr : ℕ → ℕ) (tag : Point → ℕ) (tkKeys : Finset ℕ)
    (rbRoot dllHead dllTail : Word) (cs : List (List Point)) (ownRows : Rows 12) : Prop :=
  ∃ (rbRows chRows ptRows : Rows 12) (rbTree : Tree) (es : List ChunkEntry),
    ownRows = rbRows ∪ chRows ∪ ptRows ∧
    rbRows.Disjoint chRows ∧ rbRows.Disjoint ptRows ∧ chRows.Disjoint ptRows ∧
    cs = es.map ChunkEntry.pts ∧
    (∀ e ∈ es, ∀ p ∈ e.pts, tkAddr (tag p) ∈ tkKeys) ∧
    (es.map ChunkEntry.key).Pairwise (· < ·) ∧
    ChunkDLL12 tkAddr tag chRows ptRows .nil .nil dllHead dllTail es ∧
    rbRoot = root rbTree ∧
    rbRows.keys = names rbTree ∧
    Stored (Barrier.projectN 8 rbRows) rbTree ∧
    Separate rbTree ∧
    ExtraNil4 rbRows ∧
    References (es.map ChunkEntry.addr).toFinset rbTree ∧
    Disjoint (es.map ChunkEntry.addr).toFinset (names rbTree) ∧
    (contents id rbTree).WF (compareOn (chKey es)) ∧
    (contents id rbTree).toList = es.map (fun e => Word.ptr e.addr)

theorem ChunkTreeRep12.empty (tkAddr tag tkKeys) :
    ChunkTreeRep12 tkAddr tag tkKeys .nil .nil .nil [] ∅ := by
  refine ⟨∅, ∅, ∅, .nil, [], by simp,
    fun _ h _ => Finmap.notMem_empty h,
    fun _ h _ => Finmap.notMem_empty h,
    fun _ h _ => Finmap.notMem_empty h,
    rfl, (fun _ h => by cases h), List.Pairwise.nil, ⟨rfl, rfl, rfl, rfl⟩,
    rfl, by simp [names], .nil, trivial, fun _ _ rd => by simp at rd,
    trivial, by simp [names], RBNode.WF_iff.mpr ⟨trivial, ⟨.black, 0, .nil⟩⟩, rfl⟩

theorem ChunkTreeRep12.card_eq {tkAddr tag tkKeys rbRoot dllHead dllTail cs ownRows}
    (h : ChunkTreeRep12 tkAddr tag tkKeys rbRoot dllHead dllTail cs ownRows) :
    ownRows.keys.card = 2 * cs.length + totalPts cs ∧ ownRows.keys.card ≤ 3 * totalPts cs := by
  obtain ⟨rbRows, chRows, ptRows, rbTree, es, rfl, hRC, hRP, hCP, rfl, _, _, hdll, _, hrbK, _, hsep, _, _, _, _, htoL⟩ := h
  have hdis1 : (rbRows ∪ chRows).Disjoint ptRows := rows_disjoint_union_left.mpr ⟨hRP, hCP⟩
  have hrbCard : rbRows.keys.card = es.length := by
    rw [hrbK, names_card_eq_size hsep, ← PrimaryRBTree.contents_size id rbTree, RBNode.size_eq, htoL, List.length_map]
  have hchCard : chRows.keys.card = es.length := hdll.ch_card
  have hptCard : ptRows.keys.card = totalPts (es.map ChunkEntry.pts) := hdll.keys_eq.2.2
  have hle := ChunkDLL12.len_le_totalPts es
  rw [rows_union_card hdis1, rows_union_card hRC, hrbCard, hchCard, hptCard, List.length_map]
  omega

theorem ChunkTreeRep12.closed10 {tkAddr tag tkKeys rbRoot dllHead dllTail cs ownRows}
    (h : ChunkTreeRep12 tkAddr tag tkKeys rbRoot dllHead dllTail cs ownRows) :
    Closed10 (ownRows.keys ∪ tkKeys) ownRows := by
  obtain ⟨rbRows, chRows, ptRows, rbTree, es, rfl, hRC, hRP, hCP, _, htk, _, hdll, _, hrbK, hst, _, hen, href, _⟩ := h
  obtain ⟨hcCh, hcPt⟩ := hdll.closed10 htk
  have hcRb : Closed10 (rbRows.keys ∪ (es.map ChunkEntry.addr).toFinset) rbRows :=
    extraNil4_closed10 (stored_closed4 hrbK hst href) hen
  have hchK : chRows.keys = (es.map ChunkEntry.addr).toFinset := hdll.keys_eq.1
  intro i row rd f a hptr
  have hsubR : rbRows.keys ∪ chRows.keys ⊆ (rbRows ∪ chRows ∪ ptRows).keys ∪ tkKeys := by
    intro x hx; rw [Finmap.keys_union, Finmap.keys_union]
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
  have hsubCP : chRows.keys ∪ ptRows.keys ∪ tkKeys ⊆ (rbRows ∪ chRows ∪ ptRows).keys ∪ tkKeys := by
    intro x hx; rw [Finmap.keys_union, Finmap.keys_union]
    rcases Finset.mem_union.mp hx with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    · exact Finset.mem_union_right _ h3
  by_cases h1 : i ∈ rbRows
  · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1] at rd
    exact hsubR (hchK ▸ hcRb i row rd f a hptr)
  · by_cases h2 : i ∈ chRows
    · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1] at rd
      exact hsubCP (hcCh i row rd f a hptr)
    · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2)] at rd
      exact hsubCP (hcPt i row rd f a hptr)

end ChunkStructures

/-! ### 3. Sorted RB-Tree `toList` & Lower-Bound Hit Lemmas -/

section SortedRB

/-- Two strictly key-ordered lists with the same key-injective membership are equal. -/
theorem sorted_eq_of_mem_iff {α : Type*} (k : α → ℝ) {xs ys : List α}
    (hx : xs.Pairwise (fun a b => k a < k b))
    (hy : ys.Pairwise (fun a b => k a < k b))
    (heq : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact False.elim ((heq y).mpr (.head _) |> List.not_mem_nil)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim ((heq x).mp (.head _) |> List.not_mem_nil)
    | cons y ys =>
      obtain ⟨hx1, hxs⟩ := List.pairwise_cons.mp hx
      obtain ⟨hy1, hys⟩ := List.pairwise_cons.mp hy
      have hxy : x = y := by
        rcases List.mem_cons.mp ((heq x).mp (.head _)) with rfl | hxInY
        · rfl
        · rcases List.mem_cons.mp ((heq y).mpr (.head _)) with rfl | hyInX
          · rfl
          · exact False.elim ((hx1 y hyInX).trans (hy1 x hxInY) |>.false)
      subst hxy
      congr 1
      apply ih hxs hys; intro a
      constructor
      · intro ha
        have hne : a ≠ x := fun eq => (hx1 a ha).ne' (congrArg k eq)
        exact (List.mem_cons.mp ((heq a).mp (.tail _ ha))).resolve_left hne
      · intro ha
        have hne : a ≠ x := fun eq => (hy1 a ha).ne' (congrArg k eq)
        exact (List.mem_cons.mp ((heq a).mpr (.tail _ ha))).resolve_left hne

theorem rb_ordered_toList_lt {α : Type*} {k : α → ℝ} {t : RBNode α}
    (hord : t.Ordered (compareOn k)) : t.toList.Pairwise (fun a b => k a < k b) :=
  hord.toList_sorted.imp fun h => compare_lt_iff_lt.mp h.1

theorem rb_erase_mem_iff {α : Type*} {k : α → ℝ} {t : RBNode α}
    (hord : t.Ordered (compareOn k)) (x : ℝ) (a : α) :
    a ∈ (t.erase (fun b => compare x (k b))).toList ↔ a ∈ t.toList ∧ k a ≠ x := by
  rw [RBNode.erase, RBNode.setBlack_toList]
  induction t with
  | nil => simp [RBNode.del]
  | node c l v r il ir =>
    obtain ⟨left, right, lo, ro⟩ := RBNode.Ordered.eq_2 .. ▸ hord
    have hL : ∀ w ∈ l.toList, k w < k v := fun w hw =>
      compare_lt_iff_lt.mp ((RBNode.All_def.mp left) w (RBNode.mem_toList.mp hw)).1
    have hR : ∀ w ∈ r.toList, k v < k w := fun w hw =>
      compare_lt_iff_lt.mp ((RBNode.All_def.mp right) w (RBNode.mem_toList.mp hw)).1
    specialize il lo; specialize ir ro
    cases cmp : compare x (k v) with
    | eq =>
      have hxv : x = k v := compare_eq_iff_eq.mp cmp
      simp only [RBNode.del, cmp, DCH.Columns.Tree.mem_append_tree, RBNode.toList_node,
        List.mem_append, List.mem_cons]
      constructor
      · rintro (haL | haR)
        · exact ⟨.inl haL, (hxv ▸ hL a haL).ne⟩
        · exact ⟨.inr (.inr haR), (hxv ▸ hR a haR).ne'⟩
      · rintro ⟨haL | rfl | haR, hne⟩
        · exact .inl haL
        · exact False.elim (hne hxv.symm)
        · exact .inr haR
    | lt =>
      have hxv : x < k v := compare_lt_iff_lt.mp cmp
      cases cl : l.isBlack <;> simp only [RBNode.del, cmp, cl, RBNode.balLeft_toList,
        RBNode.toList_node, List.mem_append, List.mem_cons, il]
      all_goals
        constructor
        · rintro (⟨h1, h2⟩ | rfl | h3)
          · exact ⟨.inl h1, h2⟩
          · exact ⟨.inr (.inl rfl), hxv.ne'⟩
          · exact ⟨.inr (.inr h3), (hxv.trans (hR a h3)).ne'⟩
        · rintro ⟨h1 | rfl | h3, hne⟩
          · exact .inl ⟨h1, hne⟩
          · exact .inr (.inl rfl)
          · exact .inr (.inr h3)
    | gt =>
      have hxv : k v < x := compare_gt_iff_gt.mp cmp
      cases cr : r.isBlack <;> simp only [RBNode.del, cmp, cr, RBNode.balRight_toList,
        RBNode.toList_node, List.mem_append, List.mem_cons, ir]
      all_goals
        constructor
        · rintro (h1 | rfl | ⟨h3, h4⟩)
          · exact ⟨.inl h1, ((hL a h1).trans hxv).ne⟩
          · exact ⟨.inr (.inl rfl), hxv.ne⟩
          · exact ⟨.inr (.inr h3), h4⟩
        · rintro ⟨h1 | rfl | h3, hne⟩
          · exact .inl h1
          · exact .inr (.inl rfl)
          · exact .inr (.inr ⟨h3, hne⟩)

theorem rb_insert_mem_iff {α : Type*} {k : α → ℝ} {t : RBNode α}
    (hwf : t.WF (compareOn k)) (v : α) (hfresh : ∀ a ∈ t.toList, k a ≠ k v) (a : α) :
    a ∈ (t.insert (compareOn k) v).toList ↔ a = v ∨ a ∈ t.toList := by
  obtain ⟨_, _, hbal⟩ := hwf.out.2
  rw [RBNode.mem_toList, RBNode.mem_toList, RBNode.mem_insert hbal hwf.out.1]
  have hno : ∀ ha : a ∈ t, t.find? (compareOn k v) ≠ some a := fun ha hf => by
    have hEq : k v = k a :=
      compare_eq_iff_eq.mp (by simpa [compareOn] using RBNode.find?_some_eq_eq (Option.mem_def.mpr hf))
    exact hfresh a (RBNode.mem_toList.mpr ha) hEq.symm
  grind

theorem rb_ordered_congr {α : Type*} {k1 k2 : α → ℝ} {t : RBNode α}
    (hord : t.Ordered (compareOn k1)) (heq : ∀ a ∈ t.toList, k1 a = k2 a) :
    t.Ordered (compareOn k2) := by
  induction t with
  | nil => trivial
  | node c l v r il ir =>
    obtain ⟨hl, hr, lo, ro⟩ := RBNode.Ordered.eq_2 .. ▸ hord
    have hvEq : k1 v = k2 v := heq v (by simp)
    rw [RBNode.Ordered.eq_2]
    refine ⟨?_, ?_, il lo fun a ha => heq a (by simp [ha]), ir ro fun a ha => heq a (by simp [ha])⟩
    · rw [RBNode.All_def] at hl ⊢
      intro a ha
      have haEq : k1 a = k2 a := heq a (by simp [RBNode.mem_toList.mpr ha])
      exact ⟨by simpa [compareOn, haEq, hvEq] using (hl a ha).1⟩
    · rw [RBNode.All_def] at hr ⊢
      intro a ha
      have haEq : k1 a = k2 a := heq a (by simp [RBNode.mem_toList.mpr ha])
      exact ⟨by simpa [compareOn, haEq, hvEq] using (hr a ha).1⟩

theorem rb_wf_congr {α : Type*} {k1 k2 : α → ℝ} {t : RBNode α}
    (hwf : t.WF (compareOn k1)) (heq : ∀ a ∈ t.toList, k1 a = k2 a) :
    t.WF (compareOn k2) :=
  RBNode.WF_iff.mpr ⟨rb_ordered_congr hwf.out.1 heq, hwf.out.2⟩

theorem rb_toList_erase {α : Type*} {k : α → ℝ} {t : RBNode α}
    (hwf : t.WF (compareOn k)) {L R : List α} {v : α}
    (htoL : t.toList = L ++ v :: R) :
    (t.erase (fun b => compare (k v) (k b))).WF (compareOn k) ∧
    (t.erase (fun b => compare (k v) (k b))).toList = L ++ R := by
  have hcut : (fun b => compare (k v) (k b)) = compareOn k v := rfl
  have hwf' : (t.erase (fun b => compare (k v) (k b))).WF (compareOn k) := by
    rw [hcut]; exact hwf.erase
  have hpwAll : (L ++ v :: R).Pairwise (fun a b => k a < k b) := htoL ▸ rb_ordered_toList_lt hwf.out.1
  have hpwSub : (L ++ R).Pairwise (fun a b => k a < k b) := by
    rw [List.pairwise_append] at hpwAll ⊢
    obtain ⟨hL, hvR, hcross⟩ := hpwAll
    obtain ⟨hv, hR⟩ := List.pairwise_cons.mp hvR
    exact ⟨hL, hR, fun a ha b hb => hcross a ha b (.tail _ hb)⟩
  have hneLR : ∀ a ∈ L ++ R, k a ≠ k v := by
    intro a ha
    rw [List.pairwise_append] at hpwAll
    obtain ⟨_, hvR, hcross⟩ := hpwAll
    obtain ⟨hv, _⟩ := List.pairwise_cons.mp hvR
    rcases List.mem_append.mp ha with haL | haR
    · exact (hcross a haL v (.head _)).ne
    · exact (hv a haR).ne'
  refine ⟨hwf', sorted_eq_of_mem_iff k (rb_ordered_toList_lt hwf'.out.1) hpwSub fun a => ?_⟩
  rw [rb_erase_mem_iff hwf.out.1 (k v) a, htoL]
  constructor
  · rintro ⟨hm, hne⟩
    rcases List.mem_append.mp hm with hL | hvR
    · exact List.mem_append_left _ hL
    · rcases List.mem_cons.mp hvR with rfl | hR
      · exact False.elim (hne rfl)
      · exact List.mem_append_right _ hR
  · intro hm
    refine ⟨?_, hneLR a hm⟩
    rcases List.mem_append.mp hm with hL | hR
    · exact List.mem_append_left _ hL
    · exact List.mem_append_right _ (.tail _ hR)

theorem rb_toList_insert {α : Type*} {k : α → ℝ} {t : RBNode α}
    (hwf : t.WF (compareOn k)) {L R : List α} {v : α}
    (htoL : t.toList = L ++ R)
    (hpw : (L ++ v :: R).Pairwise (fun a b => k a < k b)) :
    (t.insert (compareOn k) v).WF (compareOn k) ∧
    (t.insert (compareOn k) v).toList = L ++ v :: R := by
  have hwf' : (t.insert (compareOn k) v).WF (compareOn k) := hwf.insert
  have hfresh : ∀ a ∈ t.toList, k a ≠ k v := by
    rw [htoL]; intro a ha
    rw [List.pairwise_append] at hpw
    obtain ⟨_, hvR, hcross⟩ := hpw
    obtain ⟨hv, _⟩ := List.pairwise_cons.mp hvR
    rcases List.mem_append.mp ha with haL | haR
    · exact (hcross a haL v (.head _)).ne
    · exact (hv a haR).ne'
  refine ⟨hwf', sorted_eq_of_mem_iff k (rb_ordered_toList_lt hwf'.out.1) hpw fun a => ?_⟩
  rw [rb_insert_mem_iff hwf v hfresh a, htoL]
  constructor
  · rintro (rfl | hm)
    · exact List.mem_append_right _ (.head _)
    · rcases List.mem_append.mp hm with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (.tail _ hR)
  · intro hm
    rcases List.mem_append.mp hm with hL | hvR
    · exact .inr (List.mem_append_left _ hL)
    · rcases List.mem_cons.mp hvR with rfl | hR
      · exact .inl rfl
      · exact .inr (List.mem_append_right _ hR)

theorem pairwise_x_chunks {es : List ChunkEntry}
    (hord : ((es.flatMap ChunkEntry.pts).map Prod.fst).Pairwise (· < ·)) :
    (es.map ChunkEntry.key).Pairwise (· < ·) ∧
    (∀ e ∈ es, ∀ p ∈ e.pts, p.1 ≤ e.key) ∧
    (∀ L e R, es = L ++ e :: R → ∀ p ∈ e.pts, ∀ a ∈ L, a.key < p.1) := by
  have hflat : ∀ (xs : List Point), (xs.map Prod.fst).Pairwise (· < ·) →
      ∀ (hne : xs ≠ []) p, p ∈ xs → p.1 ≤ (xs.getLast hne).1 := by
    intro xs hpw hne p hp
    induction xs with
    | nil => exact False.elim (hne rfl)
    | cons x rest ih =>
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hp; subst hp; simp
      | cons y ys =>
        rw [List.map_cons, List.pairwise_cons] at hpw
        rw [List.getLast_cons (List.cons_ne_nil y ys)]
        rcases List.mem_cons.mp hp with rfl | hr
        · exact (hpw.1 _ (List.mem_map_of_mem (List.getLast_mem (List.cons_ne_nil y ys)))).le
        · exact ih hpw.2 (List.cons_ne_nil y ys) hr
  have hmem_flat : ∀ {a : ChunkEntry} {xs : List ChunkEntry}, a ∈ xs → a.last ∈ xs.flatMap ChunkEntry.pts :=
    fun ha => List.mem_flatMap.mpr ⟨_, ha, List.getLast_mem _⟩
  refine ⟨?_, ?_, ?_⟩
  · induction es with
    | nil => exact .nil
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.pairwise_append] at hord
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih hord.2.1⟩
      obtain ⟨e2, he2, rfl⟩ := List.mem_map.mp hx
      exact hord.2.2 e.last.1 (List.mem_map_of_mem (List.getLast_mem e.ne))
        e2.last.1 (List.mem_map_of_mem (hmem_flat he2))
  · intro e he p hp
    obtain ⟨L, R, rfl⟩ := List.append_of_mem he
    simp only [List.flatMap_append, List.flatMap_cons, List.map_append, List.pairwise_append] at hord
    exact hflat e.pts hord.2.1.1 e.ne p hp
  · intro L e R heq p hp a ha
    subst heq
    simp only [List.flatMap_append, List.flatMap_cons, List.map_append, List.pairwise_append] at hord
    exact hord.2.2 a.last.1 (List.mem_map_of_mem (hmem_flat ha))
      p.1 (List.mem_append_left _ (List.mem_map_of_mem hp))

/-- On a chunk RB-tree whose chunks flatten to an x-strictly-increasing chain,
`rbLowerBoundFn (chKey es) p.1 rbTree none` returns the exact unique chunk containing `p`. -/
theorem rbLowerBound_hit {es : List ChunkEntry} {rbTree : Tree}
    (hnd : (es.map ChunkEntry.addr).Nodup)
    (hordPts : ((es.flatMap ChunkEntry.pts).map Prod.fst).Pairwise (· < ·))
    (hordRB : (contents id rbTree).Ordered (compareOn (chKey es)))
    (htoL : (contents id rbTree).toList = es.map (fun e => Word.ptr e.addr))
    {L R : List ChunkEntry} {e : ChunkEntry} (heq : es = L ++ e :: R) {p : Point} (hp : p ∈ e.pts) :
    rbLowerBoundFn (chKey es) p.1 rbTree none = some (.ptr e.addr) := by
  obtain ⟨hpwKey, hleKey, hltPrev⟩ := pairwise_x_chunks hordPts
  have heMem : e ∈ es := heq ▸ List.mem_append_right _ (.head _)
  have hspec := rbLowerBoundFn_spec (key := chKey es) p.1 rbTree hordRB none (fun _ h => by cases h) (fun _ h => by cases h)
  have heInList : Word.ptr e.addr ∈ (contents id rbTree).toList := htoL ▸ List.mem_map_of_mem heMem
  have hke : chKey es (.ptr e.addr) = e.key := chKey_of_mem hnd heMem
  have hpLeE : p.1 ≤ chKey es (.ptr e.addr) := hke.symm ▸ hleKey e heMem p hp
  cases hres : rbLowerBoundFn (chKey es) p.1 rbTree none with
  | none =>
    rw [hres] at hspec
    exact False.elim ((hspec.2 (.ptr e.addr) heInList).not_ge hpLeE)
  | some ans =>
    rw [hres] at hspec
    obtain ⟨hmem | hnone, hpLeAns, hmin⟩ := hspec
    · rw [htoL] at hmem
      obtain ⟨e', he'Mem, rfl⟩ := List.mem_map.mp hmem
      have hke' : chKey es (.ptr e'.addr) = e'.key := chKey_of_mem hnd he'Mem
      have hle1 : e'.key ≤ e.key := by
        have := hmin (.ptr e.addr) heInList hpLeE
        rwa [hke, hke'] at this
      have hpLeE' : p.1 ≤ e'.key := hke' ▸ hpLeAns
      rw [heq] at he'Mem
      rcases List.mem_append.mp he'Mem with hInL | hInER
      · exact False.elim ((hltPrev L e R heq p hp e' hInL).not_ge hpLeE')
      · rcases List.mem_cons.mp hInER with rfl | hInR
        · rfl
        · rw [heq, List.map_append, List.map_cons, List.pairwise_append] at hpwKey
          obtain ⟨heLtR, _⟩ := List.pairwise_cons.mp hpwKey.2.1
          exact False.elim ((heLtR e'.key (List.mem_map_of_mem hInR)).not_ge hle1)
    · cases hnone

end SortedRB

/-! ### 4. Hardware-`.release` Destructors & Retirers (`freeChunkDLL12`, `freeChunkTree12`, `retireChunkDLL12`) -/

section Destructors

theorem PtListOwned12.arenaSpine {tkAddr tag ptRows addrs headW tailW pts}
    (h : PtListOwned12 tkAddr tag ptRows addrs headW tailW pts) :
    Arena.SpineAt 1 ptRows addrs ∧ headW = Arena.front addrs .nil := by
  induction addrs generalizing ptRows headW pts with
  | nil =>
    cases pts with
    | nil => obtain ⟨_, rfl, _⟩ := h; exact ⟨trivial, rfl⟩
    | cons _ _ => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil =>
          obtain ⟨rfl, _, row, rfl, _, r1, _⟩ := h
          exact ⟨⟨⟨row, by simp, r1⟩, trivial⟩, rfl⟩
        | cons _ _ => exact False.elim h
    | cons b bs =>
      cases pts with
      | nil => exact False.elim h
      | cons p ps =>
        cases ps with
        | nil => exact False.elim h
        | cons q qs =>
          obtain ⟨rfl, _, row, restRows, rfl, haNot, _, r1, _, htail⟩ := h
          obtain ⟨hsp, _⟩ := ih htail
          refine ⟨⟨⟨row, Finmap.lookup_insert _, r1⟩, spineAt_mono hsp fun i hi => ?_⟩, rfl⟩
          have hne : i ≠ a := fun eq => haNot (eq ▸ htail.keys_eq.1.symm ▸ List.mem_toFinset.mpr hi)
          exact Finmap.lookup_insert_of_ne _ hne

/-- One iteration of `freeChunkDLL12`: load `ptHead = rCur[1]` and `nextCh = rCur[5]`,
hardware-`.release` the point list via `sweepChain12` on field `1`, hardware-`.release` `rCur`,
advance `rCur := rNext`, and refresh `rFlag := (rCur == rStop)`. -/
def freeChunkStep12 {R : ℕ} (rCur rStop rPt rPtNext rNext rNil rFlag rTmp : Fin R) : Routine R 12 :=
  let load : Script R 12 := ops [.read rCur 1 rPt, .read rCur 5 rNext]
  let adv : Script R 12 := ops [.assignment (.copy rNext rCur)]
  .seq rTmp (load.code rTmp)
    (.seq rTmp (sweepChain12 rPt rPtNext rNil 1)
      (.seq rTmp (releaseReg12 rCur)
        (.seq rTmp (adv.code rTmp)
          (setEqFlag12 rCur rStop rFlag rTmp))))

/-- Hardware-`.release` every chunk record and point-list cell in a `ChunkDLL12` segment
from `rCur` up to `rStop`. Zero allocations, reclaims 100% of `chRows ∪ ptRows`. -/
def freeChunkDLL12 {R : ℕ} (rCur rStop rPt rPtNext rNext rNil rFlag rTmp : Fin R) : Routine R 12 :=
  .seq rTmp (setEqFlag12 rCur rStop rFlag rTmp)
    (.repeatWhile (.equal rFlag rNil) rTmp (freeChunkStep12 rCur rStop rPt rPtNext rNext rNil rFlag rTmp))

private theorem freeChunkStep12_runs {R : ℕ}
    {rCur rStop rPt rPtNext rNext rNil rFlag rTmp : Fin R}
    (hdist : [rCur, rStop, rPt, rPtNext, rNext, rNil, rFlag, rTmp].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chRows ptRows frame : Rows 12} {leftW rightW headW tailW : Word}
    {e : ChunkEntry} {rest : List ChunkEntry}
    (hheap : s.heap = (chRows ∪ ptRows) ∪ frame)
    (hdisCP : chRows.Disjoint ptRows)
    (hdisCF : (chRows ∪ ptRows).Disjoint frame)
    (hstop : ∀ a, rightW = .ptr a → a ∉ chRows.keys)
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW (e :: rest))
    (hcur : s.reg rCur = headW) (hstopReg : s.reg rStop = rightW) (hnil : s.reg rNil = .nil) :
    ∃ s' chRest ptRest headR tailR work,
      (freeChunkStep12 rCur rStop rPt rPtNext rNext rNil rFlag rTmp).Runs s s' work s.size ∧
      work ≤ 4 * e.pts.length + 18 ∧
      s'.size ≤ s.size ∧
      s'.heap = (chRest ∪ ptRest) ∪ frame ∧
      chRest.Disjoint ptRest ∧ (chRest ∪ ptRest).Disjoint frame ∧
      (∀ a, rightW = .ptr a → a ∉ chRest.keys) ∧
      ChunkDLL12 tkAddr tag chRest ptRest (.ptr e.addr) rightW headR tailR rest ∧
      s'.reg rCur = (if rest = [] then rightW else headR) ∧
      s'.reg rStop = rightW ∧ s'.reg rNil = .nil ∧
      s'.reg rFlag = (if s'.reg rCur = rightW then .scalar 1 else .nil) ∧
      (∀ reg : Fin R, reg ≠ rCur → reg ≠ rPt → reg ≠ rPtNext → reg ≠ rNext →
        reg ≠ rFlag → s'.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hCS, hCP, hCPN, hCN, hCZ, hCFl, _⟩, ⟨hSP, hSPN, hSN, hSZ, hSFl, _⟩,
    ⟨hPPN, hPN, hPZ, hPFl, _⟩, ⟨hPNN, hPNZ, hPNFl, _⟩, ⟨hNZ, hNFl, _⟩, ⟨hZFl, _⟩, _, _⟩ := hd
  have hhead : ∃ row chRest pt1 ptRest headR tailR nextW ptHead ptTail ptAddrs,
      headW = .ptr e.addr ∧
      chRows = chRest.insert e.addr row ∧ e.addr ∉ chRest.keys ∧
      ptRows = pt1 ∪ ptRest ∧ pt1.Disjoint ptRest ∧
      row 1 = ptHead ∧ row 5 = nextW ∧
      nextW = (if rest = [] then rightW else headR) ∧
      PtListOwned12 tkAddr tag pt1 ptAddrs ptHead ptTail e.pts ∧
      ChunkDLL12 tkAddr tag chRest ptRest (.ptr e.addr) rightW headR tailR rest := by
    cases rest with
    | nil =>
      obtain ⟨rfl, rfl, row, rfl, _, ⟨ptHead, ptTail, ptAddrs, r1, hpt⟩, _, _, _, r5, _⟩ := hdll
      refine ⟨row, ∅, ptRows, ∅, .nil, .nil, rightW, ptHead, ptTail, ptAddrs, rfl,
        ?_, by simp, by simp, fun _ _ m => Finmap.notMem_empty m,
        r1, r5, rfl, hpt, ⟨rfl, rfl, rfl, rfl⟩⟩
      apply Finmap.ext_lookup; intro i
      by_cases hi : i = e.addr
      · subst hi; simp
      · rw [Finmap.lookup_insert_of_ne _ hi, rows_singleton_lookup_ne hi, Finmap.lookup_empty]
    | cons e2 rs =>
      obtain ⟨rfl, _, row, chRest, pt1, ptRest, rfl, haNot, rfl, hdisP,
        ⟨_, ⟨ptHead, ptTail, ptAddrs, r1, hpt1⟩, _, _, _, r5, _⟩, htail⟩ := hdll
      exact ⟨row, chRest, pt1, ptRest, .ptr e2.addr, tailW, .ptr e2.addr, ptHead, ptTail, ptAddrs,
        rfl, rfl, haNot, rfl, hdisP, r1, r5, by simp, hpt1, htail⟩
  obtain ⟨row, chRest, pt1, ptRest, headR, tailR, nextW, ptHead, ptTail, ptAddrs,
    rfl, rfl, haNot, rfl, hdisP, hr1, hr5, hnextEq, hpt1, hdllRest⟩ := hhead
  have hcurPtr : s.reg rCur = .ptr e.addr := hcur
  have hlkRow : s.heap.lookup e.addr = some row := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  let loadSc : Script R 12 := ops [.read rCur 1 rPt, .read rCur 5 rNext]
  let s1 := (s.put rPt ptHead).put rNext nextW
  have hev1 : loadSc.exec s = some s1 := by
    simp [loadSc, ops, Script.exec, Atom.exec, Store.put, hcurPtr, hlkRow, hr1, hr5,
      Function.update_of_ne hCP, s1]
  have step1 := (loadSc.sound rTmp hev1).1
  have hcost1 : loadSc.cost ≤ 4 := by simp [loadSc, ops, Script.cost]
  have hdisC_P1 : (chRest.insert e.addr row).Disjoint pt1 := fun i h1 h2 =>
    hdisCP i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisC_PR : (chRest.insert e.addr row).Disjoint ptRest := fun i h1 h2 =>
    hdisCP i h1 (Finmap.mem_union.mpr (.inr h2))
  have hdisP1_F : pt1.Disjoint frame := fun i h1 h2 =>
    hdisCF i (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h1)))) h2
  have hdisPR_F : ptRest.Disjoint frame := fun i h1 h2 =>
    hdisCF i (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h1)))) h2
  have hdisC_F : (chRest.insert e.addr row).Disjoint frame := fun i h1 h2 =>
    hdisCF i (Finmap.mem_union.mpr (.inl h1)) h2
  let framePt := (chRest.insert e.addr row ∪ ptRest) ∪ frame
  have hdisP1_FP : pt1.Disjoint framePt :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisC_P1, hdisP⟩, hdisP1_F⟩
  have hs1Heap : s1.heap = pt1 ∪ framePt := by
    change s.heap = pt1 ∪ framePt
    rw [hheap]
    apply Finmap.ext_lookup; intro i
    by_cases hp1 : i ∈ pt1
    · have hnc : i ∉ chRest.insert e.addr row := fun m => hdisC_P1 i m hp1
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hp1)))),
        Finmap.lookup_union_right hnc, Finmap.lookup_union_left hp1, Finmap.lookup_union_left hp1]
    · rw [Finmap.lookup_union_right hp1]
      by_cases hc : i ∈ chRest.insert e.addr row
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hc)), Finmap.lookup_union_left hc,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hc)), Finmap.lookup_union_left hc]
      · by_cases hpr : i ∈ ptRest
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hpr)))),
            Finmap.lookup_union_right hc, Finmap.lookup_union_right hp1,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpr)), Finmap.lookup_union_right hc]
        · have h1 : i ∉ chRest.insert e.addr row ∪ (pt1 ∪ ptRest) := fun m =>
            (Finmap.mem_union.mp m).elim hc fun m2 => (Finmap.mem_union.mp m2).elim hp1 hpr
          have h2 : i ∉ chRest.insert e.addr row ∪ ptRest := fun m => (Finmap.mem_union.mp m).elim hc hpr
          rw [Finmap.lookup_union_right h1, Finmap.lookup_union_right h2]
  have hs1Pt : s1.reg rPt = ptHead := by simp [s1, Store.put, Function.update_of_ne hPN]
  have hs1Nil : s1.reg rNil = .nil := by
    simp [s1, Store.put, Function.update_of_ne (Ne.symm hNZ), Function.update_of_ne (Ne.symm hPZ), hnil]
  obtain ⟨hptKeys, hptNd, hptLen⟩ := hpt1.keys_eq
  obtain ⟨hspPt, hfrontPt⟩ := hpt1.arenaSpine
  have hspS1 : Arena.SpineAt 1 s1.heap ptAddrs := hs1Heap ▸ spineAt_union_left hspPt
  obtain ⟨s2, step2, hs2HeapRaw, _, _, hs2Keep⟩ :=
    sweepChain12_runs hPPN hPZ hPNZ 1 s1 ptAddrs hptNd hspS1 (hs1Pt.trans hfrontPt) hs1Nil
  have hs2Heap : s2.heap = framePt := by
    rw [hs2HeapRaw, hs1Heap]
    exact clearedRows_union_disjoint hdisP1_FP hptKeys.symm
  have hsz2 : s2.size ≤ s.size := by
    unfold PointerMachine.Store.size
    rw [hs2Heap, show s.heap = pt1 ∪ framePt from hs1Heap, rows_union_card hdisP1_FP]; omega
  have hs2Cur : s2.reg rCur = .ptr e.addr :=
    (hs2Keep rCur hCP hCPN).trans
      (by simp [s1, Store.put, Function.update_of_ne hCN, Function.update_of_ne hCP, hcurPtr])
  have heMemS2 : e.addr ∈ s2.heap := by
    rw [hs2Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))
  let s3 : PointerMachine.Store R 12 := ⟨s2.reg, s2.heap.erase e.addr⟩
  have step3 := releaseReg12_runs rCur s2 hs2Cur heMemS2
  have hsz3 : s3.size ≤ s2.size := by
    change (s2.heap.erase e.addr).keys.card ≤ s2.heap.keys.card
    rw [Finmap.keys_erase]; exact Finset.card_erase_le
  have hs3Heap : s3.heap = (chRest ∪ ptRest) ∪ frame := by
    change s2.heap.erase e.addr = _; rw [hs2Heap]
    have heNotPR : e.addr ∉ ptRest := fun m => hdisC_PR e.addr (Finmap.mem_insert.mpr (.inl rfl)) m
    have heNotF : e.addr ∉ frame := fun m => hdisC_F e.addr (Finmap.mem_insert.mpr (.inl rfl)) m
    apply Finmap.ext_lookup; intro i
    by_cases hi : i = e.addr
    · subst hi
      have h1 : e.addr ∉ chRest := fun m => haNot (Finmap.mem_keys.mpr m)
      rw [Finmap.lookup_erase, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 heNotPR),
        Finmap.lookup_eq_none.mpr heNotF]
    · rw [Finmap.lookup_erase_ne hi]
      by_cases hcr : i ∈ chRest
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hcr)))),
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hcr)), Finmap.lookup_insert_of_ne _ hi,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcr)), Finmap.lookup_union_left hcr]
      · have hnIns : i ∉ chRest.insert e.addr row := fun m => (Finmap.mem_insert.mp m).elim hi hcr
        by_cases hpr : i ∈ ptRest
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpr)), Finmap.lookup_union_right hnIns,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hpr)), Finmap.lookup_union_right hcr]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnIns hpr),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hcr hpr)]
  have hs3Next : s3.reg rNext = nextW :=
    (hs2Keep rNext (Ne.symm hPN) (Ne.symm hPNN)).trans (by simp [s1, Store.put])
  let s4 := s3.put rCur nextW
  have ev4 : (ops [.assignment (.copy rNext rCur)] : Script R 12).exec s3 = some s4 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs3Next, s4]
  have step4 := ((ops [.assignment (.copy rNext rCur)] : Script R 12).sound rTmp ev4).1
  have hcost4 : (ops [.assignment (.copy rNext rCur)] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  let s5 := s4.put rFlag (if s4.reg rCur = s4.reg rStop then .scalar 1 else .nil)
  have step5 := setEqFlag12_runs rCur rStop rFlag rTmp s4
  have hfull : (freeChunkStep12 rCur rStop rPt rPtNext rNext rNil rFlag rTmp).Runs s s5 _ _ :=
    Routine.seq_runs rTmp step1 (Routine.seq_runs rTmp step2
      (Routine.seq_runs rTmp step3 (Routine.seq_runs rTmp step4 step5)))
  have hs5Keep : ∀ reg : Fin R, reg ≠ rCur → reg ≠ rPt → reg ≠ rPtNext → reg ≠ rNext →
      reg ≠ rFlag → s5.reg reg = s.reg reg := by
    intro reg hC hP hPN' hN hFl
    simp only [s5, s4, s3, Store.put, Function.update_of_ne hFl, Function.update_of_ne hC]
    rw [hs2Keep reg hP hPN']
    simp [s1, Store.put, Function.update_of_ne hN, Function.update_of_ne hP]
  have hs4Stop : s4.reg rStop = rightW :=
    (Function.update_of_ne (Ne.symm hCS) ..).trans
      ((hs2Keep rStop hSP hSPN).trans
        (by simp [s1, Store.put, Function.update_of_ne hSN, Function.update_of_ne hSP, hstopReg]))
  have hs5Cur : s5.reg rCur = nextW := by simp [s5, s4, Store.put, Function.update_of_ne hCFl]
  have hs5Stop : s5.reg rStop = rightW := (hs5Keep rStop (Ne.symm hCS) hSP hSPN hSN hSFl).trans hstopReg
  have hs5Nil : s5.reg rNil = .nil := (hs5Keep rNil (Ne.symm hCZ) (Ne.symm hPZ) (Ne.symm hPNZ) (Ne.symm hNZ) hZFl).trans hnil
  have hs5Flag : s5.reg rFlag = if s5.reg rCur = rightW then .scalar 1 else .nil := by
    rw [hs5Cur]; simp only [s5, Store.put, Function.update_self, hs4Stop]; simp [s4, Store.put]
  have hdisRest : chRest.Disjoint ptRest := fun i h1 h2 => hdisC_PR i (Finmap.mem_insert.mpr (.inr h1)) h2
  have hdisRestF : (chRest ∪ ptRest).Disjoint frame := rows_disjoint_union_left.mpr
    ⟨fun i h1 h2 => hdisC_F i (Finmap.mem_insert.mpr (.inr h1)) h2, hdisPR_F⟩
  have hstopRest : ∀ a, rightW = .ptr a → a ∉ chRest.keys := fun a ha m =>
    hstop a ha (by simp [Finmap.mem_keys, Finmap.mem_keys.mp m])
  refine ⟨s5, chRest, ptRest, headR, tailR, _,
    hfull.mono le_rfl (by change max s.size (max s.size (max s2.size (max s3.size s3.size))) ≤ s.size; omega),
    by omega, hsz3.trans hsz2, hs3Heap, hdisRest, hdisRestF, hstopRest, hdllRest,
    hs5Cur.trans hnextEq, hs5Stop, hs5Nil, hs5Flag, hs5Keep⟩

private theorem freeChunkDLLLoop_runs {R : ℕ}
    {rCur rStop rPt rPtNext rNext rNil rFlag rTmp : Fin R}
    (hdist : [rCur, rStop, rPt, rPtNext, rNext, rNil, rFlag, rTmp].Nodup)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ} {rightW : Word} {frame : Rows 12}
    (es : List ChunkEntry) :
    ∀ (s : PointerMachine.Store R 12) (chRows ptRows : Rows 12) (leftW headW tailW : Word),
      s.heap = (chRows ∪ ptRows) ∪ frame →
      chRows.Disjoint ptRows → (chRows ∪ ptRows).Disjoint frame →
      (∀ a, rightW = .ptr a → a ∉ chRows.keys) →
      ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es →
      s.reg rCur = (if es = [] then rightW else headW) →
      s.reg rStop = rightW → s.reg rNil = .nil →
      s.reg rFlag = (if s.reg rCur = rightW then .scalar 1 else .nil) →
      ∃ u work,
        (Routine.repeatWhile (.equal rFlag rNil) rTmp
          (freeChunkStep12 rCur rStop rPt rPtNext rNext rNil rFlag rTmp)).Runs s u work s.size ∧
        work ≤ 4 * totalPts (es.map ChunkEntry.pts) + 20 * es.length + 2 ∧
        u.heap = frame ∧
        (∀ reg : Fin R, reg ≠ rCur → reg ≠ rPt → reg ≠ rPtNext → reg ≠ rNext →
          reg ≠ rFlag → u.reg reg = s.reg reg) := by
  induction es with
  | nil =>
    intro s chRows ptRows leftW headW tailW hheap _ _ _ hdll hcur _ hnil hflag
    obtain ⟨rfl, rfl, _, _⟩ := hdll
    have hfl1 : s.reg rFlag = .scalar 1 := by simp [hflag, hcur]
    have hbr : (Comparison.equal rFlag rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    exact ⟨s, 1, Routine.while_done hbr, by simp, by simp [hheap], fun _ _ _ _ _ _ => rfl⟩
  | cons e rest ih =>
    intro s chRows ptRows leftW headW tailW hheap hdisCP hdisCF hstop hdll hcur hstopReg hnil hflag
    rw [ite_eq_right (List.cons_ne_nil e rest)] at hcur
    have hheadEq : headW = .ptr e.addr := by
      cases rest with
      | nil => exact hdll.1
      | cons _ _ => exact hdll.1
    have hneStop : s.reg rCur ≠ rightW := by
      rw [hcur, hheadEq]; intro eq; exact hstop e.addr eq.symm (hdll.keys_eq.1.symm ▸ List.mem_toFinset.mpr (.head _))
    have hfl0 : s.reg rFlag = .nil := by rw [hflag, ite_eq_right hneStop]
    have hbrLoop : (Comparison.equal rFlag rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    obtain ⟨s', chRest, ptRest, headR, tailR, w1, hbody, hw1, hs'Sz, hs'Heap, hdisCP', hdisCF', hstop',
      hdll', hs'Cur, hs'Stop, hs'Nil, hs'Flag, hs'Keep⟩ :=
      freeChunkStep12_runs hdist s hheap hdisCP hdisCF hstop hdll hcur hstopReg hnil
    obtain ⟨u, wT, hrunT, hwT, huHeap, huKeep⟩ :=
      ih s' chRest ptRest (.ptr e.addr) headR tailR hs'Heap hdisCP' hdisCF' hstop' hdll' hs'Cur hs'Stop hs'Nil hs'Flag
    have hloop := Routine.while_step hbrLoop hbody hrunT
    refine ⟨u, _, hloop.mono le_rfl (by omega), ?_, huHeap,
      fun reg hC hP hPN hN hFl => (huKeep reg hC hP hPN hN hFl).trans (hs'Keep reg hC hP hPN hN hFl)⟩
    simp only [List.map_cons, totalPts_cons, List.length_cons]
    omega

theorem freeChunkDLL12_runs {R : ℕ}
    {rCur rStop rPt rPtNext rNext rNil rFlag rTmp : Fin R}
    (hdist : [rCur, rStop, rPt, rPtNext, rNext, rNil, rFlag, rTmp].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chRows ptRows frame : Rows 12} {leftW rightW headW tailW : Word} {es : List ChunkEntry}
    (hheap : s.heap = (chRows ∪ ptRows) ∪ frame)
    (hdisCP : chRows.Disjoint ptRows) (hdisCF : (chRows ∪ ptRows).Disjoint frame)
    (hstop : ∀ a, rightW = .ptr a → a ∉ chRows.keys)
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows leftW rightW headW tailW es)
    (hcur : s.reg rCur = (if es = [] then rightW else headW))
    (hstopReg : s.reg rStop = rightW) (hnil : s.reg rNil = .nil) :
    ∃ u work,
      (freeChunkDLL12 rCur rStop rPt rPtNext rNext rNil rFlag rTmp).Runs s u work s.size ∧
      work ≤ 4 * totalPts (es.map ChunkEntry.pts) + 20 * es.length + 6 ∧
      u.heap = frame ∧
      (∀ reg : Fin R, reg ≠ rCur → reg ≠ rPt → reg ≠ rPtNext → reg ≠ rNext →
        reg ≠ rFlag → u.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, _, _, _, _, hCFl, _⟩, ⟨_, _, _, _, hSFl, _⟩, _, _, _, ⟨hZFl, _⟩, _, _⟩ := hd
  let s1 := s.put rFlag (if s.reg rCur = s.reg rStop then .scalar 1 else .nil)
  have step1 := setEqFlag12_runs rCur rStop rFlag rTmp s
  have hs1Cur : s1.reg rCur = (if es = [] then rightW else headW) := (Function.update_of_ne hCFl ..).trans hcur
  have hs1Stop : s1.reg rStop = rightW := (Function.update_of_ne hSFl ..).trans hstopReg
  have hs1Nil : s1.reg rNil = .nil := (Function.update_of_ne hZFl ..).trans hnil
  have hs1Flag : s1.reg rFlag = if s1.reg rCur = rightW then .scalar 1 else .nil := by
    rw [hs1Cur, ← hcur]; simp [s1, Store.put, hstopReg]
  obtain ⟨u, wL, hrunL, hwL, huHeap, huKeep⟩ :=
    freeChunkDLLLoop_runs hdist es s1 chRows ptRows leftW headW tailW hheap hdisCP hdisCF hstop hdll
      hs1Cur hs1Stop hs1Nil hs1Flag
  have hfull : (freeChunkDLL12 rCur rStop rPt rPtNext rNext rNil rFlag rTmp).Runs s u _ _ :=
    Routine.seq_runs rTmp step1 hrunL
  exact ⟨u, _, hfull.mono le_rfl (by change max s.size s.size ≤ s.size; omega), by omega, huHeap,
    fun reg hC hP hPN hN hFl => (huKeep reg hC hP hPN hN hFl).trans (Function.update_of_ne hFl ..)⟩

/-- Hardware-`.release` an entire `ChunkTreeRep12` (`rbRows ∪ chRows ∪ ptRows`).
Inputs: `rRb = rbRoot`, `rDll = dllHead`, `rNil = .nil`.
Reclaims 100% of `ownRows` with zero allocations. -/
def freeChunkTree12 {R : ℕ} (rRb rDll rS1 rS2 rS3 rNil rFlag rTmp : Fin R) : Routine R 12 :=
  .seq rTmp (freeRBTree12 rRb rS1 rS2 rS3 rNil rFlag rTmp)
    (.seq rTmp ((assign (.clear rRb) : Script R 12).code rTmp)
      (freeChunkDLL12 rDll rRb rS1 rS2 rS3 rNil rFlag rTmp))

theorem freeChunkTree12_runs {R : ℕ}
    {rRb rDll rS1 rS2 rS3 rNil rFlag rTmp : Fin R}
    (hdist : [rRb, rDll, rS1, rS2, rS3, rNil, rFlag, rTmp].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ} {tkKeys : Finset ℕ}
    {rbRoot dllHead dllTail : Word} {cs : List (List Point)} {ownRows frame : Rows 12}
    (hheap : s.heap = ownRows ∪ frame) (hdis : ownRows.Disjoint frame)
    (hrep : ChunkTreeRep12 tkAddr tag tkKeys rbRoot dllHead dllTail cs ownRows)
    (hrb : s.reg rRb = rbRoot) (hdll : s.reg rDll = dllHead) (hnil : s.reg rNil = .nil) :
    ∃ u work,
      (freeChunkTree12 rRb rDll rS1 rS2 rS3 rNil rFlag rTmp).Runs s u work s.size ∧
      work ≤ 4 * totalPts cs + 68 * cs.length + 20 ∧
      u.heap = frame ∧
      (∀ reg : Fin R, reg ≠ rRb → reg ≠ rDll → reg ≠ rS1 → reg ≠ rS2 → reg ≠ rS3 →
        reg ≠ rFlag → u.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hRD, hR1, hR2, hR3, hRZ, hRFl, hRT⟩, ⟨hD1, hD2, hD3, hDZ, hDFl, hDT⟩,
    ⟨h12, h13, h1Z, h1Fl, h1T⟩, ⟨h23, h2Z, h2Fl, h2T⟩, ⟨h3Z, h3Fl, h3T⟩, ⟨hZFl, hZT⟩, hFlT, _⟩ := hd
  obtain ⟨rbRows, chRows, ptRows, rbTree, es, rfl, hRC, hRP, hCP, rfl, _, _, hdllRep,
    rfl, hrbK, hst, hsep, _, _, _, _, htoL⟩ := hrep
  have hrbSize : rbTree.size = es.length := by
    rw [← PrimaryRBTree.contents_size id rbTree, RBNode.size_eq, htoL, List.length_map]
  have hdisRF : rbRows.Disjoint frame := fun i h1 h2 =>
    hdis i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2
  have hdisCF : (chRows ∪ ptRows).Disjoint frame := rows_disjoint_union_left.mpr
    ⟨fun i h1 h2 => hdis i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2,
     fun i h1 h2 => hdis i (Finmap.mem_union.mpr (.inr h1)) h2⟩
  have hdisR_Rest : rbRows.Disjoint ((chRows ∪ ptRows) ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hRC, hRP⟩, hdisRF⟩
  have hsHeap1 : s.heap = rbRows ∪ ((chRows ∪ ptRows) ∪ frame) := by
    rw [hheap, rows_union_assoc rbRows chRows ptRows, rows_union_assoc rbRows (chRows ∪ ptRows) frame]
  have hdistRB : [rRb, rS1, rS2, rS3, rNil, rFlag, rTmp].Nodup := by
    simp [List.nodup_cons, hR1, hR2, hR3, hRZ, hRFl, hRT, h12, h13, h1Z, h1Fl, h1T,
      h23, h2Z, h2Fl, h2T, h3Z, h3Fl, h3T, hZFl, hZT, hFlT]
  obtain ⟨s1, w1, step1, hw1, hs1Heap, hs1Keep⟩ :=
    freeRBTree12_runs hdistRB rbTree s hsHeap1 hdisR_Rest hrbK hst hsep hrb hnil
  have hsz1 : s1.size ≤ s.size := by
    unfold PointerMachine.Store.size
    rw [hs1Heap, hsHeap1, rows_union_card hdisR_Rest]; omega
  let s2 := s1.put rRb .nil
  have ev2 : (assign (.clear rRb) : Script R 12).exec s1 = some s2 := rfl
  have step2 := ((assign (.clear rRb) : Script R 12).sound rTmp ev2).1
  have hcost2 : (assign (.clear rRb) : Script R 12).cost ≤ 2 := by simp [assign, Script.cost]
  have hs2Dll : s2.reg rDll = (if es = [] then .nil else dllHead) := by
    have h1 : s2.reg rDll = dllHead :=
      (Function.update_of_ne (Ne.symm hRD) ..).trans ((hs1Keep rDll (Ne.symm hRD) hD1 hD2 hD3 hDFl).trans hdll)
    rw [h1]; cases es with
    | nil => obtain ⟨_, _, rfl, _⟩ := hdllRep; rfl
    | cons _ _ => rfl
  have hs2Rb : s2.reg rRb = .nil := Function.update_self ..
  have hs2Nil : s2.reg rNil = .nil :=
    (Function.update_of_ne (Ne.symm hRZ) ..).trans ((hs1Keep rNil (Ne.symm hRZ) (Ne.symm h1Z) (Ne.symm h2Z) (Ne.symm h3Z) hZFl).trans hnil)
  have hdistDLL : [rDll, rRb, rS1, rS2, rS3, rNil, rFlag, rTmp].Nodup := by
    simp [List.nodup_cons, Ne.symm hRD, hD1, hD2, hD3, hDZ, hDFl, hDT,
      hR1, hR2, hR3, hRZ, hRFl, hRT, h12, h13, h1Z, h1Fl, h1T, h23, h2Z, h2Fl, h2T, h3Z, h3Fl, h3T, hZFl, hZT, hFlT]
  obtain ⟨u, w3, step3, hw3, huHeap, huKeep⟩ :=
    freeChunkDLL12_runs hdistDLL s2 hs1Heap hCP hdisCF (fun _ h => by cases h) hdllRep hs2Dll hs2Rb hs2Nil
  have hfull : (freeChunkTree12 rRb rDll rS1 rS2 rS3 rNil rFlag rTmp).Runs s u _ _ :=
    Routine.seq_runs rTmp step1 (Routine.seq_runs rTmp step2 step3)
  refine ⟨u, _, hfull.mono le_rfl (by change max s.size (max s1.size s1.size) ≤ s.size; omega),
    by simp only [List.length_map]; omega, huHeap, ?_⟩
  intro reg hR hD h1 h2 h3 hFl
  rw [huKeep reg hD h1 h2 h3 hFl]
  exact (Function.update_of_ne hR ..).trans (hs1Keep reg hR h1 h2 h3 hFl)

/-- One iteration of `retireChunkDLL12`: load `ptHead := rCur[1]`, advance `rCur := rCur[5]`,
append all point tags of `ptHead` onto `(rGoneHead, rGoneTail)` via `pushGonePtList12`,
and refresh `rFlag := (rCur == rStop)`. -/
def retireChunkStep12 {R : ℕ}
    (rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0 : Fin R) : Routine R 12 :=
  let load : Script R 12 := ops [.read rCur 1 rPt, .read rCur 5 rCur]
  .seq rT0 (load.code rT0)
    (.seq rT0 (pushGonePtList12 rPt rGoneHead rGoneTail rAr rNil rPTk rCell rFlag rT0)
      (setEqFlag12 rCur rStop rFlag rT0))

/-- Walk a read-only `ChunkSlice12` from `rCur` up to `rStop`, appending every point's
ticket onto `(rGoneHead, rGoneTail)` inside `callRows`. -/
def retireChunkDLL12 {R : ℕ}
    (rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0 : Fin R) : Routine R 12 :=
  .seq rT0 (setEqFlag12 rCur rStop rFlag rT0)
    (.repeatWhile (.equal rFlag rNil) rT0
      (retireChunkStep12 rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0))

private theorem retireChunkLoop_runs {R : ℕ}
    {rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0 : Fin R}
    (hdist : [rCur, rStop, rGoneHead, rGoneTail, rAr, rNil, rPt, rPTk, rCell, rFlag, rT0].Nodup)
    (frozen : Finset ℕ) {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets frame : Rows 12} {stopW : Word}
    (htkPts : ∀ q, tag q ∈ lineSet → PolyPage.PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (cs : List (List Point)) :
    ∀ (s : PointerMachine.Store R 12) (callRows : Rows 12) (order addrs acc : List ℕ),
      s.heap = callRows ∪ frame → callRows.Disjoint frame →
      CallPool12 tickets callRows (s.reg rAr) order →
      frozen ⊆ callRows.keys → (∀ a ∈ addrs, a ∉ frozen) →
      s.reg rStop = stopW → s.reg rNil = .nil →
      s.reg rFlag = (if s.reg rCur = stopW then .scalar 1 else .nil) →
      ChunkSlice12 tkAddr tag frame stopW (s.reg rCur) cs →
      (∀ c ∈ cs, ∀ p ∈ c, tag p ∈ lineSet) →
      TkChain12 tkAddr callRows addrs (s.reg rGoneHead) (s.reg rGoneTail) acc →
      ∃ t callRows' order' addrs' work,
        (Routine.repeatWhile (.equal rFlag rNil) rT0
          (retireChunkStep12 rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0)).Runs s t
          work (s.size + totalPts cs) ∧
        work ≤ 35 * totalPts cs + 18 * cs.length + 2 ∧
        t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
        CallPool12 tickets callRows' (t.reg rAr) order' ∧
        callRows'.keys.card = callRows.keys.card + totalPts cs ∧
        (∀ i ∈ frozen, callRows'.lookup i = callRows.lookup i) ∧
        (∀ a ∈ addrs', a ∉ frozen) ∧
        TkChain12 tkAddr callRows' addrs' (t.reg rGoneHead) (t.reg rGoneTail) (acc ++ cs.flatten.map tag) ∧
        (∀ reg : Fin R, reg ≠ rCur → reg ≠ rGoneHead → reg ≠ rGoneTail → reg ≠ rAr →
          reg ≠ rPt → reg ≠ rPTk → reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hCS, hCGH, hCGT, hCA, hCZ, hCPt, hCPTk, hCC, hCFl, hC0⟩,
    ⟨hSGH, hSGT, hSA, hSZ, hSPt, hSPTk, hSC, hSFl, hS0⟩,
    ⟨hGHGT, hGHA, hGHZ, hGHPt, hGHPTk, hGHC, hGHFl, hGH0⟩,
    ⟨hGTA, hGTZ, hGTPt, hGTPTk, hGTC, hGTFl, hGT0⟩,
    ⟨hAZ, hAPt, hAPTk, hAC, hAFl, hA0⟩,
    ⟨hZPt, hZPTk, hZC, hZFl, hZ0⟩,
    ⟨hPtPTk, hPtC, hPtFl, hPt0⟩, ⟨hPTkC, hPTkFl, hPTk0⟩, ⟨hCFl2, hC02⟩, hFl0, _⟩ := hd
  have hdistPush : [rPt, rGoneHead, rGoneTail, rAr, rNil, rPTk, rCell, rFlag, rT0].Nodup := by
    simp [List.nodup_cons, Ne.symm hGHPt, Ne.symm hGTPt, Ne.symm hAPt, Ne.symm hZPt, hPtPTk, hPtC, hPtFl, hPt0,
      hGHGT, hGHA, hGHZ, hGHPTk, hGHC, hGHFl, hGH0, hGTA, hGTZ, hGTPTk, hGTC, hGTFl, hGT0,
      hAZ, hAPTk, hAC, hAFl, hA0, hZPTk, hZC, hZFl, hZ0, hPTkC, hPTkFl, hPTk0, hCFl2, hC02, hFl0]
  induction cs with
  | nil =>
    intro s callRows order addrs acc hheap hdis hpool hfrzSub hfrzDis _ hnil hflag hslice _ hchain
    have hcurEq : s.reg rCur = stopW := hslice
    have hfl1 : s.reg rFlag = .scalar 1 := by simp [hflag, hcurEq]
    have hbr : (Comparison.equal rFlag rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    exact ⟨s, callRows, order, addrs, 1, Routine.while_done hbr, by simp,
      hheap, hdis, hpool, by simp, fun _ _ => rfl, hfrzDis, by simpa using hchain,
      fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons pts rest ih =>
    intro s callRows order addrs acc hheap hdis hpool hfrzSub hfrzDis hstopReg hnil hflag hslice hcsIn hchain
    obtain ⟨ptr, row, ptHead, nextW, p, ps, hcurPtr, hneStop, rdF, hptsEq, hr1, _, _, hr5, hptList, hrestSlice⟩ := hslice
    have hfl0 : s.reg rFlag = .nil := by rw [hflag, ite_eq_right (hcurPtr ▸ hneStop)]
    have hbrLoop : (Comparison.equal rFlag rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    have hnotC : ptr ∉ callRows := fun m => hdis ptr m (Finmap.mem_of_lookup_eq_some rdF)
    have hlkS : s.heap.lookup ptr = some row := by rw [hheap, Finmap.lookup_union_right hnotC, rdF]
    let loadSc : Script R 12 := ops [.read rCur 1 rPt, .read rCur 5 rCur]
    let s1 := (s.put rPt ptHead).put rCur nextW
    have ev1 : loadSc.exec s = some s1 := by
      simp [loadSc, ops, Script.exec, Atom.exec, Store.put, hcurPtr, hlkS, hr1, hr5,
        Function.update_of_ne hCPt, s1]
    have step1 := (loadSc.sound rT0 ev1).1
    have hcost1 : loadSc.cost ≤ 4 := by simp [loadSc, ops, Script.cost]
    have hs1Keep : ∀ reg : Fin R, reg ≠ rPt → reg ≠ rCur → s1.reg reg = s.reg reg := fun reg h1 h2 =>
      (Function.update_of_ne h2 ..).trans (Function.update_of_ne h1 ..)
    have hs1Pt : s1.reg rPt = ptHead := by simp [s1, Store.put, Function.update_of_ne (Ne.symm hCPt)]
    have hs1Cur : s1.reg rCur = nextW := Function.update_self ..
    obtain ⟨s2, c2, ord2, addrs2, w2, step2, hw2, hs2Heap, hdis2, hpool2, hc2Card, hc2Pres,
        hfrzDis2, hchain2, hs2Keep⟩ :=
      pushGonePtList12_runs hdistPush s1 frozen hheap hdis htkPts
        (hs1Keep rAr hAPt (Ne.symm hCA) ▸ hpool) hfrzSub hfrzDis
        ((hs1Keep rNil hZPt (Ne.symm hCZ)).trans hnil)
        (hs1Pt ▸ hptsEq ▸ hptList) (hcsIn pts (.head _))
        (hs1Keep rGoneHead hGHPt (Ne.symm hCGH) ▸
         hs1Keep rGoneTail hGTPt (Ne.symm hCGT) ▸ hchain)
    let s3 := s2.put rFlag (if s2.reg rCur = s2.reg rStop then .scalar 1 else .nil)
    have step3 := setEqFlag12_runs rCur rStop rFlag rT0 s2
    have hbody : (retireChunkStep12 rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0).Runs s s3 _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
    have hsz2 : s2.size = s.size + pts.length := by
      unfold PointerMachine.Store.size
      rw [hs2Heap, rows_union_card hdis2, hc2Card, hheap, rows_union_card hdis]; omega
    have hfrzSub2 : frozen ⊆ c2.keys := fun i hi => by
      have hm := Finmap.mem_keys.mp (hfrzSub hi)
      obtain ⟨r, rd⟩ := Option.ne_none_iff_exists'.mp (Finmap.lookup_eq_none.not.mpr (not_not.mpr hm))
      exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some ((hc2Pres i hi).trans rd))
    have hs3Keep : ∀ reg : Fin R, reg ≠ rCur → reg ≠ rGoneHead → reg ≠ rGoneTail → reg ≠ rAr →
        reg ≠ rPt → reg ≠ rPTk → reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → s3.reg reg = s.reg reg := by
      intro reg hC hGH hGT hA hPt hPTk hCl hFl h0
      exact (Function.update_of_ne hFl ..).trans
        ((hs2Keep reg hPt hGH hGT hA hPTk hCl hFl h0).trans (hs1Keep reg hPt hC))
    have hs2Cur : s2.reg rCur = nextW :=
      (hs2Keep rCur hCPt hCGH hCGT hCA hCPTk hCC hCFl hC0).trans hs1Cur
    have hs2Stop : s2.reg rStop = stopW :=
      (hs2Keep rStop hSPt hSGH hSGT hSA hSPTk hSC hSFl hS0).trans ((hs1Keep rStop hSPt (Ne.symm hCS)).trans hstopReg)
    have hs3Cur : s3.reg rCur = nextW := (Function.update_of_ne hCFl ..).trans hs2Cur
    have hs3Stop : s3.reg rStop = stopW := (Function.update_of_ne hSFl ..).trans hs2Stop
    have hs3Nil : s3.reg rNil = .nil :=
      (hs3Keep rNil (Ne.symm hCZ) (Ne.symm hGHZ) (Ne.symm hGTZ) (Ne.symm hAZ) hZPt hZPTk hZC hZFl hZ0).trans hnil
    have hs3Flag : s3.reg rFlag = if s3.reg rCur = stopW then .scalar 1 else .nil := by
      rw [hs3Cur]; simp only [s3, Store.put, Function.update_self, hs2Cur, hs2Stop]
    have hs3Ar : s3.reg rAr = s2.reg rAr := Function.update_of_ne hAFl ..
    have hs3GH : s3.reg rGoneHead = s2.reg rGoneHead := Function.update_of_ne hGHFl ..
    have hs3GT : s3.reg rGoneTail = s2.reg rGoneTail := Function.update_of_ne hGTFl ..
    obtain ⟨t, callRows', ord', addrs', wT, hrunT, hwT, htHeap, hdis', hpool', hcard', hpresT,
        hfrzDis', hchain', htKeep⟩ :=
      ih s3 c2 ord2 addrs2 (acc ++ pts.map tag) hs2Heap hdis2
        (hs3Ar.symm ▸ hpool2) hfrzSub2 hfrzDis2 hs3Stop hs3Nil hs3Flag
        (hs3Cur ▸ hrestSlice) (fun c hc => hcsIn c (.tail _ hc))
        (hs3GH.symm ▸ hs3GT.symm ▸ hchain2)
    have hbody' : (retireChunkStep12 rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0).Runs s s3
        (35 * pts.length + 16) (s.size + pts.length) :=
      hbody.mono (by omega) (by change max s.size (max (s.size + pts.length) s2.size) ≤ _; rw [hsz2]; omega)
    have hloop := Routine.while_step hbrLoop hbody' hrunT
    have hsz3 : s3.size = s2.size := rfl
    refine ⟨t, callRows', ord', addrs', _,
      hloop.mono le_rfl (by simp only [totalPts_cons]; rw [hsz3, hsz2]; omega),
      by simp only [totalPts_cons, List.length_cons]; omega,
      htHeap, hdis', hpool', by simp only [totalPts_cons]; omega,
      fun i hi => (hpresT i hi).trans (hc2Pres i hi), hfrzDis',
      by simpa [List.flatten_cons, List.map_append, List.append_assoc] using hchain',
      fun reg hC hGH hGT hA hPt hPTk hCl hFl h0 =>
        (htKeep reg hC hGH hGT hA hPt hPTk hCl hFl h0).trans (hs3Keep reg hC hGH hGT hA hPt hPTk hCl hFl h0)⟩

theorem retireChunkDLL12_runs {R : ℕ}
    {rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0 : Fin R}
    (hdist : [rCur, rStop, rGoneHead, rGoneTail, rAr, rNil, rPt, rPTk, rCell, rFlag, rT0].Nodup)
    (s : PointerMachine.Store R 12) (frozen : Finset ℕ)
    {tkAddr : ℕ → ℕ} {lineSet : Finset ℕ} {tag : Point → ℕ}
    {tickets callRows frame : Rows 12} {order addrs acc : List ℕ} {stopW : Word}
    {cs : List (List Point)}
    (hheap : s.heap = callRows ∪ frame) (hdis : callRows.Disjoint frame)
    (htkPts : ∀ q, tag q ∈ lineSet → PolyPage.PointAt12 tickets (tkAddr (tag q)) (Row.ofPoint tag q))
    (hpool : CallPool12 tickets callRows (s.reg rAr) order)
    (hfrzSub : frozen ⊆ callRows.keys) (hfrzDis : ∀ a ∈ addrs, a ∉ frozen)
    (hstopReg : s.reg rStop = stopW) (hnil : s.reg rNil = .nil)
    (hslice : ChunkSlice12 tkAddr tag frame stopW (s.reg rCur) cs)
    (hcsIn : ∀ c ∈ cs, ∀ p ∈ c, tag p ∈ lineSet)
    (hchain : TkChain12 tkAddr callRows addrs (s.reg rGoneHead) (s.reg rGoneTail) acc) :
    ∃ t callRows' order' addrs' work,
      (retireChunkDLL12 rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0).Runs s t
        work (s.size + totalPts cs) ∧
      work ≤ 35 * totalPts cs + 18 * cs.length + 6 ∧
      t.heap = callRows' ∪ frame ∧ callRows'.Disjoint frame ∧
      CallPool12 tickets callRows' (t.reg rAr) order' ∧
      callRows'.keys.card = callRows.keys.card + totalPts cs ∧
      (∀ i ∈ frozen, callRows'.lookup i = callRows.lookup i) ∧
      (∀ a ∈ addrs', a ∉ frozen) ∧
      TkChain12 tkAddr callRows' addrs' (t.reg rGoneHead) (t.reg rGoneTail) (acc ++ cs.flatten.map tag) ∧
      (∀ reg : Fin R, reg ≠ rCur → reg ≠ rGoneHead → reg ≠ rGoneTail → reg ≠ rAr →
        reg ≠ rPt → reg ≠ rPTk → reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, _, _, _, _, _, _, _, hCFl, _⟩, ⟨_, _, _, _, _, _, _, hSFl, _⟩,
    ⟨_, _, _, _, _, _, hGHFl, _⟩, ⟨_, _, _, _, _, hGTFl, _⟩, ⟨_, _, _, _, hAFl, _⟩,
    ⟨_, _, _, hZFl, _⟩, _⟩ := hd
  let s1 := s.put rFlag (if s.reg rCur = s.reg rStop then .scalar 1 else .nil)
  have step1 := setEqFlag12_runs rCur rStop rFlag rT0 s
  have hs1Keep : ∀ reg : Fin R, reg ≠ rFlag → s1.reg reg = s.reg reg := fun reg h => Function.update_of_ne h ..
  obtain ⟨t, callRows', ord', addrs', wL, hrunL, hwL, htHeap, hdis', hpool', hcard', hpres,
      hfrzDis', hchain', htKeep⟩ :=
    retireChunkLoop_runs hdist frozen htkPts cs s1 callRows order addrs acc hheap hdis
      (hs1Keep rAr hAFl ▸ hpool) hfrzSub hfrzDis ((hs1Keep rStop hSFl).trans hstopReg)
      ((hs1Keep rNil hZFl).trans hnil)
      (by simp [s1, Store.put, hstopReg, Function.update_of_ne hCFl])
      (hs1Keep rCur hCFl ▸ hslice) hcsIn
      (hs1Keep rGoneHead hGHFl ▸ hs1Keep rGoneTail hGTFl ▸ hchain)
  have hfull : (retireChunkDLL12 rCur rStop rGoneHead rGoneTail rAr rNil rPt rPTk rCell rFlag rT0).Runs s t _ _ :=
    Routine.seq_runs rT0 step1 hrunL
  exact ⟨t, callRows', ord', addrs', _,
    hfull.mono le_rfl (by change max s.size (s.size + totalPts cs) ≤ _; omega),
    by omega, htHeap, hdis', hpool', hcard', hpres, hfrzDis', hchain',
    fun reg hC hGH hGT hA hPt hPTk hCl hFl h0 =>
      (htKeep reg hC hGH hGT hA hPt hPTk hCl hFl h0).trans (hs1Keep reg hFl)⟩

end Destructors
end DCH.Unified.Bootstrap.PrimaryChunkDLL
