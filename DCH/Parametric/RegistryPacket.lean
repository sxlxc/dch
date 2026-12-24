module

public import DCH.Parametric.RegistryEdit
public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

/-! A temporary enumeration packet holds stable descriptors for all
members of a bucket. Its rows can be released together after use. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence
open scoped Classical

structure Entry where
  address : ℕ
  site : Ref

def front : List Entry→Word | [] => .nil | x::_ => .ptr x.address
def packetRow (c : Directory) (x : Entry) (tail : Word) : Fin 6→Word := ![.ptr (c.nodes.address x.site),tail,.nil,.nil,.nil,.nil]
def Cells (c : Directory) (h : Rows 6) : List Entry→Prop
  | [] => True
  | x::xs => h.lookup x.address=some (packetRow c x (front xs)) ∧ Cells c h xs
def names (xs : List Entry) := (xs.map Entry.address).toFinset

structure Packet (c : Directory) (base h : Rows 6) (xs : List Entry) : Prop where
  body : Cells c h xs
  unique : (xs.map Entry.address).Nodup
  outside : Disjoint base.keys (names xs)
  keys : h.keys=base.keys∪names xs
  frame : ∀i∈base.keys,h.lookup i=base.lookup i

theorem Packet.nil (c : Directory) (h : Rows 6) : Packet c h h [] :=
  ⟨trivial,by simp,by simp [names],by simp [names],fun _ _ => rfl⟩

theorem Cells.mono {c h k xs} (old : Cells c h xs) (same : ∀i∈names xs,k.lookup i=h.lookup i) : Cells c k xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have hx : x.address∈names (x::xs) := by simp [names]
    exact ⟨(same _ hx).trans old.1,ih old.2 (fun i hi => same i (by simpa [names] using Or.inr (a:=i=x.address) hi))⟩

theorem Packet.cons {c base h xs} (p : Packet c base h xs) (x : Entry) (fresh : x.address∉h.keys) :
    Packet c base (h.insert x.address (packetRow c x (front xs))) (x::xs) := by
  have ns : names xs⊆h.keys := p.keys ▸ Finset.subset_union_right
  have bs : base.keys⊆h.keys := p.keys ▸ Finset.subset_union_left
  have miss : x.address∉names xs := fun hi => fresh (ns hi)
  have free : x.address∉base.keys := fun hi => fresh (bs hi)
  refine ⟨⟨Finmap.lookup_insert _,p.body.mono (fun i hi => Finmap.lookup_insert_of_ne _ (fun eq => miss (eq ▸ hi)))⟩,
    List.nodup_cons.mpr ⟨fun hi => miss (List.mem_toFinset.mpr hi),p.unique⟩,?_,?_,?_⟩
  · simpa [names,Finset.disjoint_insert_right] using And.intro free p.outside
  · ext i;simp [Finmap.mem_keys,names] at *
    have eq := Finset.ext_iff.mp p.keys i
    simp [Finmap.mem_keys,names] at eq;rw [eq]
  · intro i hi;exact (Finmap.lookup_insert_of_ne _ (fun (eq : i=x.address) => free (eq ▸ hi))).trans (p.frame i hi)

theorem Packet.at_ {c base h xs e state} (p : Packet c base h xs) (old : At c e base state) : At c e h state := by
  refine ⟨?_,?_,old.books⟩
  · intro r hr
    obtain ⟨row,rd,ports⟩ := old.descriptors r hr
    exact ⟨_,(p.frame _ (Finmap.mem_of_lookup_eq_some rd)).trans rd,ports⟩
  · intro k r hr
    have rd := old.lanes k r hr
    exact (p.frame _ (Finmap.mem_of_lookup_eq_some rd)).trans rd

theorem Cells.live {c h xs} (cells : Cells c h xs) : names xs⊆h.keys := by
  induction xs with
  | nil => simp [names]
  | cons x xs ih => simpa [names] using Finset.insert_subset (Finmap.mem_of_lookup_eq_some cells.1) (ih cells.2)

/-- Releasing a snapshot after edits removes precisely its own rows from
the current heap, preserving all edits to the caller's other records. -/
theorem Packet.rebase {c base h k xs} (packet : Packet c base h xs)
    (stable : ∀i∈names xs,k.lookup i=h.lookup i) :
    Packet c (Arena.clearedRows k (xs.map Entry.address)) k xs := by
  have cells := packet.body.mono stable
  have live := cells.live
  refine ⟨cells,packet.unique,?_,?_,?_⟩
  · rw [Arena.clearedRows_keys];exact Finset.sdiff_disjoint
  · rw [Arena.clearedRows_keys];exact (Finset.sdiff_union_of_subset live).symm
  · intro i hi
    rw [Arena.clearedRows_keys] at hi
    rw [Arena.clearedRows_lookup]
    simp only [show i∉xs.map Entry.address from fun m => (Finset.mem_sdiff.mp hi).2 (List.mem_toFinset.mpr m),ite_false]

theorem Packet.release {c base h xs} (packet : Packet c base h xs) (s : Mem) (mem : s.heap=h)
    (ptr : s.reg (Arena.head 10)=front xs) (zero : s.reg (Arena.null 10)=.nil) :
    ∃ t,(Arena.sweepFrom 10 4 1).Runs s t (4*xs.length+1) s.size ∧ t.heap=base := by
  have first (ys : List Entry) : Arena.front (ys.map Entry.address) .nil=front ys := by cases ys <;> rfl
  have chain {ys : List Entry} (cells : Cells c h ys) : Arena.SpineAt (F:=4) 1 h (ys.map Entry.address) := by
    induction ys with
    | nil => trivial
    | cons x ys ih => exact ⟨⟨_,cells.1,(first _).symm⟩,ih cells.2⟩
  obtain ⟨t,run,back,_⟩ := Arena.sweepFrom_runs 1 s (xs.map Entry.address) packet.unique (mem ▸ chain packet.body)
    (ptr.trans (first _).symm) zero
  refine ⟨t,by simpa only [List.length_map] using run,?_⟩
  apply Finmap.ext_lookup;intro i;rw [back,mem,Arena.clearedRows_lookup]
  by_cases hi : i∈names xs
  · have no := Finset.disjoint_right.mp packet.outside hi
    simp [show i∈xs.map Entry.address from List.mem_toFinset.mp hi,Finmap.lookup_eq_none.mpr (fun h => no (Finmap.mem_keys.mpr h))]
  · simp only [show i∉xs.map Entry.address from fun m => hi (List.mem_toFinset.mpr m),ite_false]
    by_cases mem : i∈base.keys
    · exact packet.frame _ mem
    · have miss : i∉h.keys := by rw [packet.keys];simp [mem,hi]
      simp [Finmap.lookup_eq_none.mpr (fun m => miss (Finmap.mem_keys.mpr m)),Finmap.lookup_eq_none.mpr (fun m => mem (Finmap.mem_keys.mpr m))]

end DCH.IntervalTree.Registry.Native
