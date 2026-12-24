module

public import DCH.Merger.Machine.BridgeCollect

/-! Updating visibility, the public predecessor and the public successor
on stable handles commutes with allocation and reclamation of the
temporary return packet. The source-shell backlinks remain separate. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open Publish (Allocated)
open scoped Classical

structure Edit where
  addr : Option ℕ
  field : Fin 9
  value : Word

def Edit.apply (e : Edit) (h : Storage) := e.addr.elim h (fun a => setField h a e.field e.value)
def applyEdits (h : Storage) (xs : List Edit) := xs.foldl (fun k e => e.apply k) h

@[simp] theorem Edit.keys (e : Edit) (h : Storage) : (e.apply h).keys=h.keys := by cases e with | mk a f v => cases a <;> simp [apply,set_keys]

@[simp] theorem edits_keys (h : Storage) (xs : List Edit) : (applyEdits h xs).keys=h.keys := by induction xs generalizing h <;> simp_all [applyEdits]

theorem write_commute (h : Storage) (a i : ℕ) (f : Fin 9) (w : Word) (row : Fin 9→Word) (neq : i≠a) :
    setField (h.insert i row) a f w=(setField h a f w).insert i row := by
  unfold setField
  rw [Finmap.lookup_insert_of_ne _ neq.symm]
  split
  · rfl
  · apply Finmap.ext_lookup;intro j
    by_cases eq : j=i
    · subst j;simp [Finmap.lookup_insert_of_ne,neq]
    · by_cases e : j=a
      · subst j;simp [Finmap.lookup_insert_of_ne,neq.symm]
      · simp [Finmap.lookup_insert_of_ne,eq,e]

theorem base_live {base h ids a} (al : Allocated base h ids) (old : a∈base.keys) : a∈h.keys := by
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp old))
  exact Finmap.mem_of_lookup_eq_some (al.lookup lk)

theorem separate_nodes {base h ids} (al : Allocated base h ids) : ∀ i∈ids,i∉base.keys := by
  induction al with
  | nil => simp
  | push ex i row unused ih =>
    intro j member live
    rcases List.mem_cons.mp member with rfl|mem
    · exact unused (base_live ex live)
    · exact ih j mem live

theorem mirror_edit {base h ids} (al : Allocated base h ids) (e : Edit) (safe : ∀ a∈e.addr,a∈base.keys) :
    Allocated (e.apply base) (e.apply h) ids := by
  cases e with | mk addr f w =>
    cases addr with
    | none => exact al
    | some a =>
      have live := safe a rfl
      change Allocated (setField base a f w) (setField h a f w) ids
      induction al with
      | nil => exact .nil
      | @push old ns prev i row unused ih =>
        have sep : i≠a := fun eq => unused (eq ▸ base_live prev live)
        rw [write_commute _ _ _ _ _ _ sep]
        exact .push ih _ _ (by simpa only [set_keys] using unused)

theorem Edit.outside (e : Edit) (h : Storage) (a : ℕ) (away : a∉e.addr) : (e.apply h).lookup a=h.lookup a := by
  cases e with | mk addr f w =>
    cases addr with
    | none => rfl
    | some i =>
      have ne : a≠i := fun eq => away (by simp [eq])
      unfold apply;simp only [Option.elim_some];unfold setField;split <;> simp [Finmap.lookup_insert_of_ne,ne]

theorem nodes_same (P : Routine R F) {h k : Storage} {w ids as}
    (v : Nodes (interface P) h w ids as) (same : ∀ a∈ids,k.lookup a=h.lookup a) : Nodes (interface P) k w ids as := by
  induction v with
  | nil => exact .nil
  | @cons i q r ns xs live val tail ih =>
    exact .cons ((same i List.mem_cons_self).trans live) val (ih (fun a x => same a (.tail _ x)))

theorem mirror_list {base h ids} (al : Allocated base h ids) (es : List Edit)
    (safe : ∀ e∈es,∀ a∈e.addr,a∈base.keys) :
    Allocated (applyEdits base es) (applyEdits h es) ids ∧ ∀ a∈ids,(applyEdits h es).lookup a=h.lookup a := by
  induction es generalizing base h with
  | nil => exact ⟨al,fun _ _ => rfl⟩
  | cons e es ih =>
    have live := safe e List.mem_cons_self
    obtain ⟨a,b⟩ := ih (mirror_edit al e live) (fun z mem i v => by simpa using safe z (.tail _ mem) i v)
    refine ⟨a,fun i mem => (b i mem).trans (e.outside h i ?_)⟩
    exact fun touch => separate_nodes al i mem (live i touch)

def name (a : Option ℕ) : Word := (a.map Word.ptr).getD .nil

def rowEdits (prev : Option ℕ) (p : ℕ) : List Edit :=
  [⟨prev,6,.ptr p⟩,⟨some p,1,name prev⟩,⟨some p,2,.ptr p⟩]

def lastEdits (prev right : Option ℕ) : List Edit := [⟨prev,6,name right⟩,⟨right,1,name prev⟩]

def stitch (left right : Option ℕ) : List ℕ → List Edit
  | [] => lastEdits left right
  | q::qs => rowEdits left q++stitch (some q) right qs

theorem stitch_live (h : Storage) (l r : Option ℕ) (xs : List ℕ) (live : ∀ i∈l.toList++xs++r.toList,i∈h.keys) :
    ∀ e∈stitch l r xs,∀ a∈e.addr,a∈h.keys := by
  induction xs generalizing l with
  | nil => intro e mem;rcases List.mem_cons.mp mem with rfl|mem <;> simp_all [stitch,lastEdits]
  | cons q qs ih =>
    intro e mem a ha
    have liveQ := live q (by simp)
    have lLive (i) (v : i∈l) := live i (List.mem_append_left _ (List.mem_append_left _ (Option.mem_toList.mpr v)))
    have tail := ih (some q) (fun i hi => live i (by simp_all))
    rcases List.mem_append.mp mem with first|next
    · rcases List.mem_cons.mp first with rfl|next
      · exact lLive _ ha
      · rcases List.mem_cons.mp next with rfl|end_
        · exact (Option.some.inj ha) ▸ liveQ
        · obtain rfl := List.mem_singleton.mp end_;exact (Option.some.inj ha) ▸ liveQ
    · exact tail _ next _ ha

end DCH.Merger.Physical.BridgeCode
