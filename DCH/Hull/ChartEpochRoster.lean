module

public import DCH.Hull.ChartEpochOrder
import Mathlib.Tactic

/-! A live roster in the six-field epoch arena. The first two fields
hold the point, fields two and three the forward and backward links.
Field four is available to the owner table and field five threads the
release chain through all rows, including tombstones. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame RecordFields Arena
open scoped Classical

abbrev Row := Fin 6 → Word
abbrev Mem := Store 8 6
abbrev Value := ℕ → Point

def field (f : Fin 2) : Fin 6 := if f=0 then 3 else 2

def stamp (h : Rows 6) (dest : Word) (f : Fin 2) (v : Word) : Rows 6 :=
  match dest with
  | .ptr i => match h.lookup i with
    | some row => h.insert i (Function.update row (field f) v)
    | none => h
  | _ => h

def RowsAt (h : Rows 6) (values : Value) (e : Extra 2) (xs : List ℕ) : Prop :=
  ∀ i∈xs,∃ r,h.lookup i=some r ∧ r 0=.scalar (values i).1 ∧
    r 1=.scalar (values i).2 ∧ r 2=e i 1 ∧ r 3=e i 0

structure At (h : Rows 6) (values : Value) (e : Extra 2) (xs : List ℕ) : Prop where
  rows : RowsAt h values e xs
  chain : Thread e .nil xs .nil
  nodup : xs.Nodup

structure Changed (h k : Rows 6) (xs : List ℕ) : Prop where
  keys : k.keys=h.keys
  outside : ∀i,i∉xs → k.lookup i=h.lookup i
  kept : ∀i r,h.lookup i=some r → ∃ u,k.lookup i=some u ∧
    u 0=r 0 ∧ u 1=r 1 ∧ u 4=r 4 ∧ u 5=r 5

variable {h k m frame : Rows 6} {values : Value} {e : Extra 2} {xs : List ℕ}

theorem Changed.trans (fst : Changed h k xs) (snd : Changed k m xs) : Changed h m xs := by
  refine ⟨snd.keys.trans fst.keys,fun i out => (snd.outside i out).trans (fst.outside i out),?_⟩
  intro i r rd
  obtain ⟨u,lu,x,y,o,c⟩ := fst.kept _ _ rd
  obtain ⟨v,lv,x',y',o',c'⟩ := snd.kept _ _ lu
  exact ⟨v,lv,x'.trans x,y'.trans y,o'.trans o,c'.trans c⟩

theorem Changed.spine (same : Changed h k xs) {ys : List ℕ} (old : SpineAt (F:=4) 5 h ys) :
    SpineAt (F:=4) 5 k ys := by
  induction ys with
  | nil => trivial
  | cons i ys ih =>
    obtain ⟨⟨r,rd,link⟩,tail⟩ := old
    obtain ⟨v,lv,_,_,_,c⟩ := same.kept _ _ rd
    exact ⟨⟨v,lv,c.trans link⟩,ih tail⟩

theorem Changed.disjoint (same : Changed h k xs) (dis : h.Disjoint frame) : k.Disjoint frame := by
  intro i mem
  have kept : i∈k.keys := mem
  rw [same.keys] at kept
  exact dis i kept

theorem RowsAt.allocated (ok : RowsAt h values e xs) {i : ℕ} (hi : i∈xs) : i∈h :=
  let ⟨_,rd,_⟩ := ok i hi
  Finmap.mem_of_lookup_eq_some rd

theorem At.entries (ok : At h values e xs) :
    Entries h (front xs .nil) (xs.map values) := by
  have direct (ys : List ℕ) (prev : Word) (path : Thread e prev ys .nil)
      (kept : RowsAt h values e ys) : Entries h (front ys .nil) (ys.map values) := by
    induction ys generalizing prev with
    | nil => rfl
    | cons i ys ih =>
      obtain ⟨r,rd,x,y,n,_⟩ := kept _ List.mem_cons_self
      refine ⟨i,r,rfl,rd,x,y,?_⟩
      rw [n,path.2.1]
      exact ih _ path.2.2 (fun a ha => kept _ (.tail i ha))
  exact direct _ _ ok.chain ok.rows

theorem RowsAt.stamp (ok : RowsAt h values e xs) (dest : Word) (f : Fin 2) (v : Word) :
    RowsAt (Roster.stamp h dest f v) values (setLink e dest f v) xs := by
  cases dest with
  | nil | scalar => exact ok
  | ptr a =>
    intro i hi
    obtain ⟨r,rd,x,y,n,p⟩ := ok i hi
    by_cases eq : i=a
    · subst i
      refine ⟨Function.update r (field f) v,by simp [Roster.stamp,rd],?_⟩
      fin_cases f <;> simp [field,setLink,x,y,n,p]
    · refine ⟨r,?_,x,y,?_,?_⟩
      · simp only [Roster.stamp]
        cases lookup : h.lookup a with
        | none => exact rd
        | some row => exact (Finmap.lookup_insert_of_ne _ eq).trans rd
      · simpa [setLink,Function.update_of_ne eq] using n
      · simpa [setLink,Function.update_of_ne eq] using p

def Inside (xs : List ℕ) (w : Word) : Prop := w=.nil ∨ ∃i∈xs,w=.ptr i

theorem stamp_changed (ok : RowsAt h values e xs) {w : Word} (hit : Inside xs w)
    (f : Fin 2) (v : Word) : Changed h (stamp h w f v) xs := by
  rcases hit with rfl|⟨a,ha,rfl⟩
  · exact ⟨rfl,fun _ _ => rfl,fun _ r rd => ⟨r,rd,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨row,rd,_⟩ := ok a ha
  simp only [stamp,rd]
  refine ⟨?_,fun i miss => Finmap.lookup_insert_of_ne _ (fun eq => miss (eq ▸ ha)),?_⟩
  · have present : a∈h.keys := ok.allocated ha
    ext i
    simp only [Finmap.mem_keys,Finmap.mem_insert]
    exact ⟨fun x => x.elim (fun eq => eq.symm ▸ (show a∈h from present)) id,Or.inr⟩
  · intro i r lookup
    by_cases eq : i=a
    · subst i
      cases Option.some.inj (lookup.symm.trans rd)
      refine ⟨_,Finmap.lookup_insert _,?_⟩
      fin_cases f <;> simp [field]
    · exact ⟨r,(Finmap.lookup_insert_of_ne _ eq).trans lookup,rfl,rfl,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
