module

public import DCH.Hull.ChartSlotPool
import Mathlib.Tactic

/-! Changes to the field-zero links in a batch preserve all other
fields, including the release list and all payload pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic.Tournament
open scoped Classical

variable {h : ℕ} {d e : Table h} {xs ys zs : List (Route h)} {r : Route h}
  {m k b frame : Rows 6} {t : Mem} {old : Word} {ids more : List ℕ}

def Release (m : Rows 6) (head : Word) : Prop :=
  ∃ ids,Arena.SpineAt (F:=4) 5 m ids ∧ ids.Nodup ∧ ids.toFinset=m.keys ∧
    head=Arena.front ids .nil

structure Patches (m k : Rows 6) (ids : List ℕ) : Prop where
  keys : k.keys=m.keys
  outside : ∀i,i∉ids → k.lookup i=m.lookup i
  kept : ∀i row,m.lookup i=some row → ∃v,k.lookup i=some v ∧ ∀f : Fin 6,f≠0 → v f=row f

theorem Patch.batch {w : Word} (p : Patch m k w) (inside : ∀i,w=.ptr i → i∈ids) :
    Patches m k ids :=
  ⟨p.keys,fun i miss => p.outside i (fun eq => miss (inside i eq)),p.kept⟩

theorem Patches.refl (m : Rows 6) (ids : List ℕ) : Patches m m ids :=
  ⟨rfl,fun _ _ => rfl,fun _ row rd => ⟨row,rd,fun _ _ => rfl⟩⟩

theorem Patches.trans (p : Patches m k ids) (q : Patches k b ids) : Patches m b ids := by
  refine ⟨q.keys.trans p.keys,fun _ miss => (q.outside _ miss).trans (p.outside _ miss),?_⟩
  intro i row rd
  obtain ⟨_,lookup,held⟩ := p.kept i row rd
  obtain ⟨v,hit,same⟩ := q.kept _ _ lookup
  exact ⟨v,hit,fun f ne => (same f ne).trans (held f ne)⟩

theorem Patches.valid (patch : Patches m k ids) (before : d.Valid m) : d.Valid k := by
  refine ⟨before.bound,?_⟩
  intro z hz
  obtain ⟨_,rd,code⟩ := before.read _ hz
  obtain ⟨v,hit,same⟩ := patch.kept _ _ rd
  exact ⟨v,hit,(same _ (by decide)).trans code⟩

theorem Patches.disjoint (patch : Patches m k ids) (before : m.Disjoint frame) :
    k.Disjoint frame := by
  intro i hit
  have mem : i∈k.keys := hit
  rw [patch.keys] at mem
  exact before _ mem

theorem Patches.release (patch : Patches m k ids) (before : Release m old) :
    Release k old := by
  obtain ⟨all_,spine,nd,cover,first⟩ := before
  refine ⟨all_,?_,nd,cover.trans patch.keys.symm,first⟩
  clear first cover nd
  induction all_ with
  | nil => trivial
  | cons a all_ ih =>
    obtain ⟨⟨row,rd,link⟩,rest⟩ := spine
    obtain ⟨v,read_,kept⟩ := patch.kept _ _ rd
    exact ⟨⟨v,read_,(kept 5 (by decide)).trans link⟩,ih rest⟩

theorem Release.prepend (before : Release m old) {i n : ℕ} (free : i∉m) :
    Release (m.insert i (blank n old)) (.ptr i) := by
  obtain ⟨all_,spine,nd,cover,first⟩ := before
  have miss : i∉all_ := fun mem => free (show i∈m.keys from cover ▸ List.mem_toFinset.mpr mem)
  refine ⟨i::all_,⟨⟨_,Finmap.lookup_insert _,first⟩,?_⟩,List.nodup_cons.mpr ⟨miss,nd⟩,?_,rfl⟩
  · clear cover first nd
    induction all_ with
    | nil => trivial
    | cons a all_ ih =>
      obtain ⟨⟨row,rd,link⟩,rest⟩ := spine
      have ne : a≠i := fun eq => miss (eq ▸ List.mem_cons_self)
      exact ⟨⟨_,(Finmap.lookup_insert_of_ne _ ne).trans rd,link⟩,
        ih rest (fun mem => miss (.tail _ mem))⟩
  · rw [List.toFinset_cons,cover]
    ext; simp [Finmap.mem_keys]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
