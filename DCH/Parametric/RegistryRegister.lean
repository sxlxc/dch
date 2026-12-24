module

public import DCH.Parametric.RegistryEnrol
import Mathlib.Tactic

/-! Registering a live public page or input line stores the descriptor
backlink in field four. The old registry and unrelated rows survive. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence Merger.Physical.BridgeCode
open scoped Classical

def emptyDirectory := directory ∅ (fun _ _ => 0) (by simp [Distinct])
def emptyExtra : Extra := fun _ _ _ => .nil

theorem empty_rep (h : Rows 6) : At emptyDirectory emptyExtra h Registry.empty ∧ Closed emptyDirectory Registry.empty := by
  have eq (k : Lane) : k.get Registry.empty=Incidence.empty := by cases k <;> rfl
  constructor
  · exact ⟨fun _ hx => (Finset.notMem_empty _ hx).elim,fun _ _ hx => (Finset.notMem_empty _ hx).elim,
      fun k => ⟨fun _ => [],by rw [eq];exact Incidence.empty_rep,by simp [Incidence.Native.Scoped]⟩⟩
  · intro k;rw [eq]
    exact ⟨⟨fun _ h => h,fun _ _ => rfl⟩,⟨fun _ h => h,fun _ _ => rfl⟩⟩

theorem At.mono {c e h s} (ok : At c e h s) {t : Rows 6}
    (same : ∀ k r,r∈c.nodes.live → t.lookup (loc c k r)=h.lookup (loc c k r)) : At c e t s := by
  refine ⟨?_,fun k r hr => (same (some k) _ hr).trans (ok.lanes k r hr),ok.books⟩
  intro r hr
  obtain ⟨row,rd,ports⟩ := ok.descriptors r hr
  exact ⟨_,(same none _ hr).trans rd,ports⟩

def register (head : Bool) : Routine 14 6 := .seq 13 (allocation head) ((Script.atom (.write 0 4 3) : Code).code 13)
def backlink (c : Directory) (r : Ref) (origin : ℕ) (h : Rows 6) (x y : Word) :=
  (∃row,h.lookup origin=some row ∧ row 4=.ptr (c.nodes.address r)) ∧
    ∃row,h.lookup (c.nodes.address r)=some row ∧ row 3=.ptr origin ∧ row 4=x ∧ row 5=y

theorem register_runs (s : Mem) (c : Directory) (e : Extra) (state : State) (old : At c e s.heap state)
    (closed : Closed c state) (r : Ref) (unused : r∉c.nodes.live) (origin : ℕ) (row : Fin 6→Word)
    (ptr : s.reg 0=.ptr origin) (rd : s.heap.lookup origin=some row)
    (external_ : ∀k u,u∈c.nodes.live → loc c k u≠origin) :
    ∃ t c',(register (isHead r)).Runs s t 51 (s.size+4) ∧ At c' (moreExtra e r) t.heap state ∧ Closed c' state ∧
      c'.nodes.live=insert r c.nodes.live ∧ (∀j u,u∈c.nodes.live → loc c' j u=loc c j u) ∧
      backlink c' r origin t.heap (s.reg 1) (s.reg 2) ∧ t.reg 0=s.reg 0 ∧
      t.heap.lookup origin=some (Function.update row 4 (.ptr (c'.nodes.address r))) ∧
      (∀i∈s.heap.keys,i≠origin → t.heap.lookup i=s.heap.lookup i) ∧ t.size=s.size+4 := by
  obtain ⟨b,d,f,go,built,descriptor,kept⟩ := allocation_runs s r origin ptr
  let c' := extendedDirectory c r (index d f) (built.fresh_for old) built.injective
  have loc' (j u) : loc c' j u=if u=r then index d f j else loc c j u := by
    cases j <;> exact Function.update_apply ..
  have node : c'.nodes.address r=d := (loc' none r).trans (by simp [index])
  have stable (j u) (hu : u∈c.nodes.live) : loc c' j u=loc c j u := by
    rw [loc',ite_eq_right (fun (eq : u=r) => (unused (eq ▸ hu)).elim)]
  obtain ⟨registered,bounded⟩ := built.enrol old closed unused
  have live := Finmap.mem_of_lookup_eq_some rd
  have public_ : b.heap.lookup origin=some row := (built.unchanged _ live).trans rd
  let t : Mem := ⟨b.reg,b.heap.insert origin (Function.update row 4 (.ptr d))⟩
  have originB := kept.trans ptr
  have ev : (Script.atom (.write 0 4 3) : Code).exec b=some t := by simp [Script.exec,Atom.exec,t,originB,public_,descriptor]
  have all_ := Routine.seq_runs 13 go ((Script.atom (.write 0 4 3) : Code).sound 13 ev).1
  have no (j) : index d f j≠origin := fun eq => built.unused _ (active d f j) (eq ▸ live)
  have freshD : d≠origin := no none
  have after_ : At c' (moreExtra e r) t.heap state := by
    apply registered.mono
    intro j u hu
    change u∈insert r c.nodes.live at hu
    apply Finmap.lookup_insert_of_ne
    rcases Finset.mem_insert.mp hu with eq|mem
    · subst u;rw [loc' j r];simpa using no j
    · exact (stable _ _ mem) ▸ external_ _ _ mem
  have key : t.heap.keys=b.heap.keys := by
    change (b.heap.insert origin _).keys=_
    rw [addKey,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some public_)]
  obtain ⟨head,hit,data⟩ := built.header
  have originRecord : t.heap.lookup origin=some (Function.update row 4 (.ptr (c'.nodes.address r))) := node ▸ Finmap.lookup_insert _
  refine ⟨t,c',all_.mono (by decide) (max_le le_rfl go.output_size),after_,bounded,rfl,stable,
    ⟨⟨_,originRecord,Function.update_self ..⟩,⟨head,node ▸ (Finmap.lookup_insert_of_ne _ freshD).trans hit,data.1,data.2.1,data.2.2.1⟩⟩,
    kept,originRecord,fun i hi ne => (Finmap.lookup_insert_of_ne _ ne).trans (built.unchanged i hi),?_⟩
  have disjoint : Disjoint s.heap.keys (addresses d (lanes f)).toFinset :=
    Finset.disjoint_right.mpr (by intro i hi;exact built.unused _ (List.mem_toFinset.mp hi))
  change t.heap.keys.card=s.heap.keys.card+4
  rw [key,built.keys,Finset.card_union_of_disjoint disjoint,List.toFinset_card_of_nodup built.distinct];rfl

end DCH.IntervalTree.Registry.Native
