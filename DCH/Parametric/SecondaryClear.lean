module

public import DCH.Parametric.SecondaryPublish
import Mathlib.Tactic

/-! Bulk resetting a resident releases both its chart and all input rows.
The page, stable base header, and historical extent descriptor survive. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.SecondaryHeader
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open Incremental
open Incremental.ResidentBase (Image emptyImage)
open scoped Classical

private theorem input_front (xs : List InputRows.Cell) : Arena.front (xs.map InputRows.Cell.addr) .nil=InputRows.front xs := by
  cases xs <;> rfl

private theorem input_spine {h xs} (cells : InputRows.Cells h xs) :
    Arena.SpineAt (F:=4) 2 h (xs.map InputRows.Cell.addr) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    exact ⟨⟨_,cells.1,(input_front xs).symm⟩,ih cells.2⟩

def clearOpen : Code := ops [.read 0 1 33,.read 33 1 35,.read 33 2 34,.assignment (.clear 38)]
def clearRoots : Code := ops [.write 33 0 38,.write 33 1 38,.write 33 2 38,.assignment (.constant 0 32),.write 33 4 32]
def clear : Routine 39 6 := .seq 38 (clearOpen.code 38) (.seq 38 (Arena.sweep 35 4)
  (.seq 38 ((assign (.copy 34 35)).code 38) (.seq 38 (Arena.sweepFrom 35 4 2) (clearRoots.code 38))))

def cleared (h : Rows 6) (v : Image) :=
  Arena.clearedRows (Arena.clearedRows h v.chart.rows) (v.inputs.map InputRows.Cell.addr)

theorem cleared_lookup (h : Rows 6) (v : Image) (i : ℕ) :
    (cleared h v).lookup i=if i∈v.rows then none else h.lookup i := by
  simp only [cleared,Arena.clearedRows_lookup,Image.rows,ResidentBase.footprint,Finset.mem_union,
    InputRows.names,List.mem_toFinset]
  split_ifs <;> tauto

theorem cleared_keys (h : Rows 6) (v : Image) : (cleared h v).keys=h.keys\v.rows := by
  ext i;simp [cleared,Arena.clearedRows_keys,Image.rows,ResidentBase.footprint,InputRows.names];tauto

theorem clear_runs (s : Mem) {r a v n} (old : At s.heap r a v n) (ptr : s.reg 0=.ptr r) :
    ∃ t,clear.Runs s t (28+28*v.points.card) s.size ∧ At t.heap r a emptyImage 0 ∧ t.reg 0=.ptr r ∧
      t.heap.keys=s.heap.keys\v.rows ∧ (∀i,i≠a → i∉v.rows → t.heap.lookup i=s.heap.lookup i) ∧
      ∀row,s.heap.lookup a=some row → t.heap.lookup a=some (published row emptyImage 0) := by
  obtain ⟨page,rd,slots⟩ := old.ports
  obtain ⟨row,lk,_,head,list,_⟩ := old.header
  let b := (((s.put 33 (.ptr a)).put 35 v.head).put 34 v.list).put 38 .nil
  have start : clearOpen.exec s=some b := by
    simp [clearOpen,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,b,ptr,rd,slots.1,lk,head,list]
  obtain ⟨m,drop,heap,_,zero,ports⟩ := Arena.Managed.sweep (s:=b) (R:=35) old.state.index.managed rfl rfl
  have free (i) (hi : i∈InputRows.names v.inputs) : m.heap.lookup i=s.heap.lookup i := by
    have miss := Finset.disjoint_left.mp old.state.apart hi
    have out : i∉v.chart.rows := fun hx => miss (List.mem_toFinset.mpr hx)
    simp only [heap,Arena.clearedRows_lookup,out,ite_false];rfl
  have cells := old.state.input.cells.mono free
  let u := m.put 35 v.list
  have listPtr : m.reg 34=v.list := ports 34
  have load_ : (assign (.copy 34 35) : Code).exec m=some u := by simp [assign,Script.exec,Atom.exec,Assignment.eval,listPtr,u]
  obtain ⟨z,release,heap',_,blank,kept⟩ := Arena.sweepFrom_runs (R:=35) 2 u (v.inputs.map InputRows.Cell.addr)
    old.state.input.unique (input_spine cells) (input_front _).symm zero
  have fin : z.heap=cleared s.heap v := by rw [heap'];change Arena.clearedRows m.heap _=_;rw [heap];rfl
  change z.reg 38=.nil at blank
  have adr : z.reg 33=.ptr a := (kept 33).trans (ports 33)
  have pos : z.reg 0=.ptr r := (kept 0).trans ((ports 0).trans ptr)
  have avail : z.heap.lookup a=some row := by simp only [fin,cleared_lookup,old.header_external,ite_false,lk]
  let t : Mem := ⟨(z.put 32 (.scalar 0)).reg,z.heap.insert a (published row emptyImage 0)⟩
  have reset : clearRoots.exec z=some t := by
    simp [clearRoots,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,adr,blank,avail,t,published]
    rfl
  have full := Routine.seq_runs 38 (clearOpen.sound 38 start).1 (Routine.seq_runs 38 drop
    (Routine.seq_runs 38 ((assign (.copy 34 35)).sound 38 load_).1 (Routine.seq_runs 38 release (clearRoots.sound 38 reset).1)))
  have rest (i) (ne : i≠a) (away : i∉v.rows) : t.heap.lookup i=s.heap.lookup i := by
    change (z.heap.insert a _).lookup i=_
    simp only [Finmap.lookup_insert_of_ne _ ne,fin,cleared_lookup,away,ite_false]
  have hdr : t.heap.lookup a=some (published row emptyImage 0) := Finmap.lookup_insert _
  have size := old.state.compact
  have card := ResidentBase.points_card old.state.input
  change v.chart.rows.length≤6*v.inputs.length at size
  change v.points.card=v.inputs.length at card
  have ms : m.size≤s.size := drop.output_size
  have zs : z.size≤m.size := release.output_size
  refine ⟨t,full.mono ?_ ?_,⟨⟨_,(rest r old.distinct old.resident_external).trans rd,slots⟩,⟨_,hdr,published_header ..⟩,
    ResidentBase.Stored.empty _,old.distinct,by simp [Image.rows,emptyImage,ResidentBase.footprint,ResidentBase.emptyChart],
    by simp [Image.rows,emptyImage,ResidentBase.footprint,ResidentBase.emptyChart],by simp [Image.points,emptyImage]⟩,pos,?_,rest,?_⟩
  · change 8+1+((4*v.chart.rows.length+1)+1+(1+1+((4*(v.inputs.map _).length+1)+1+10)))≤_
    simp only [List.length_map];omega
  · change max s.size (max s.size (max m.size (max m.size z.size)))≤_;omega
  · change (z.heap.insert a _).keys=_
    have same : (z.heap.insert a (published row emptyImage 0)).keys=z.heap.keys := by
      ext i;simp [Finmap.mem_keys];intro eq;exact eq ▸ Finmap.mem_of_lookup_eq_some avail
    rw [same,fin,cleared_keys]
  · intro other same;cases Option.some.inj (same.symm.trans lk);exact hdr

end DCH.Parametric.SecondaryHeader
