module
public import DCH.Unified.Merger.TieBookWrapper.Book
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

structure Split (h a f : Heap) : Prop where
  eq : h = a ∪ f
  sep : a.Disjoint f

variable {h a b c f : Heap}

theorem Split.swap (x : Split h a (b ∪ f)) (y : b.Disjoint f) :
    Split h b (a ∪ f) ∧ a.Disjoint f := by
  obtain ⟨rfl,d⟩ := x
  obtain ⟨ab,af⟩ := rows_disjoint_union_right.mp d
  exact ⟨⟨by rw [← Finmap.union_assoc,rows_union_comm ab,Finmap.union_assoc],
    rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ab,y⟩⟩,af⟩

theorem Split.rotate (x : Split h a (b ∪ (c ∪ f))) (y : b.Disjoint (c ∪ f))
    (z : c.Disjoint f) : Split h c (a ∪ (b ∪ f)) ∧ a.Disjoint (b ∪ f) ∧ b.Disjoint f := by
  have bc := rows_disjoint_union_right.mp y
  have q := x
  rw [← Finmap.union_assoc (s₁:=b),rows_union_comm bc.1,Finmap.union_assoc] at q
  obtain ⟨u,v⟩ := q.swap (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm bc.1,z⟩)
  exact ⟨u,v,bc.2⟩

theorem Split.size (x : Split h a f) : h.keys.card = a.keys.card + f.keys.card := by
  rw [x.eq,rows_union_card x.sep]

theorem Split.fresh (x : Split h a f) {i : ℕ} (m : i ∉ h) : i ∉ a ∧ i ∉ f := by
  rwa [x.eq,Finmap.mem_union,not_or] at m

theorem Split.insert (x : Split h a f) {i : ℕ} (m : i ∉ f) (r : Row) :
    Split (h.insert i r) (a.insert i r) f :=
  ⟨by rw [x.eq,Finmap.insert_union],rows_disjoint_insert_left x.sep m⟩

theorem Split.erase (x : Split h a f) {i : ℕ} (m : i ∈ a) :
    Split (h.erase i) (a.erase i) f :=
  ⟨by rw [x.eq,rows_erase_union (fun n => x.sep i m n)],rows_disjoint_erase_left x.sep⟩

theorem Split.read (x : Split h a f) {i : ℕ} {r : Row} (l : a.lookup i = some r) :
    h.lookup i = some r := x.eq ▸ leftRead l

theorem Split.poke (x : Split h a f) {n : Option ℕ} (m : ∀ i, n = some i → i ∈ a)
    (j : Fin 10) (w : Word) : Split (updField h n j w) (updField a n j w) f :=
  ⟨by rw [x.eq,updField_union_left _ _ x.sep m],sepKeys (updField_keys ..) x.sep⟩

def table (name : Name) (S : Set Point) : LocatorTable :=
  ⟨name,fun i => if m : ∃ p ∈ S, name p = i then some m.choose else none⟩

structure Public (d : Directory) (name : Name) (h : Heap) (w : Word) (xs : List Point) : Prop where
  rows : ∃ ids, h.keys = ids.toFinset ∧ ids.Nodup ∧ ReportPacket10 d h (table name ∅) w xs ids

theorem transport {d : Directory} {loc loc' : LocatorTable} {w : Word} {xs : List Point}
    {ids : List ℕ} (p : ReportPacket10 d a loc w xs ids)
    (same : ∀ q ∈ xs, loc'.locate q = loc.locate q)
    (rd : ∀ i r, a.lookup i = some r → b.lookup i = some r) :
    ReportPacket10 d b loc' w xs ids := by
  induction xs generalizing w ids with
  | nil => cases ids <;> exact p
  | cons q xs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨e,r,l,u,v,t⟩ := p
      exact ⟨e,r,rd _ _ l,u,by rw [same q List.mem_cons_self,v],
        ih t (fun _ m => same _ (.tail _ m))⟩

theorem Public.empty (d : Directory) (name : Name) : Public d name ∅ .nil [] :=
  ⟨[],by simp,by simp,rfl⟩

theorem Public.change {d : Directory} {name name' : Name} {w : Word} {xs : List Point}
    (p : Public d name h w xs) (same : ∀ q ∈ xs, name' q = name q) : Public d name' h w xs := by
  obtain ⟨ids,k,n,r⟩ := p.rows
  exact ⟨ids,k,n,transport r same (fun _ _ => id)⟩

end DCH.Unified.Merger.TieBookWrapper
