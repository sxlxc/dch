module

public import DCH.Merger.Machine.FramedPacket
public import DCH.Merger.Machine.TwoSourcePublic
import Mathlib.Tactic

/-! Two-source merger creation and replacement executed beside an already
allocated caller heap. Input and output addresses name real records of
the combined heap. Scalar coordinates, repeated ownership, and the
reported order are unchanged by placement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource.Hosted
open PointerMachine HeapFrame
open scoped Classical

abbrev Frame := Rows program.machine.fields

def createEntry (F : Frame) (I : Inputs) (reuse : Point→Option ℕ) :=
  let a := program.marshal (placeState F program.blank) I.left
  let b := program.marshalUsing a.state (fun p => (reuse p).map (shift F)) I.right
  program.start b.state program.createLabel a.head b.head

def replaceEntry (F : Frame) (s : program.machine.State) (d : Bool) (a : ℕ) (L : List Point) (reuse : Point→Option ℕ) :=
  let pack := program.marshalUsing s (fun p => (reuse p).map (shift F)) L
  program.start pack.state (if d then right else left) (.ptr a) pack.head

theorem create_start (F : Frame) (I : Inputs) (reuse : Point→Option ℕ) :
    let a := program.marshal program.blank I.left
    let b := program.marshalUsing a.state reuse I.right
    createEntry F I reuse=placeState F (program.start b.state program.createLabel a.head b.head) := by
  have left_ := Framed.marshal program F program.blank (fun _ => none) I.left
  change program.marshal (placeState F program.blank) I.left=Framed.packet program F (program.marshal program.blank I.left) at left_
  unfold createEntry
  rw [left_];dsimp only [Framed.packet]
  rw [Framed.marshal];exact Framed.start ..

theorem replace_start (F : Frame) (s : program.machine.State) (d : Bool) (a : ℕ) (L : List Point) (reuse : Point→Option ℕ) :
    let pack := program.marshalUsing s reuse L
    replaceEntry F (placeState F s) d (shift F a) L reuse=placeState F (program.start pack.state (if d then right else left) (.ptr a) pack.head) := by
  unfold replaceEntry;rw [Framed.marshal]
  exact Framed.start program F (program.marshalUsing s reuse L).state _ (.ptr a) (program.marshalUsing s reuse L).head

theorem create (F : Frame) (I : Inputs) (legal : I.Legal) (reuse : Point→Option ℕ)
    (policy : ∀q∈I.right,∀i,reuse q=some i → (q,i)∈(program.marshal program.blank I.left).bases) :
    ∃ r loc bs,Native.Rep r.state I loc bs ∧ program.evaluates (createEntry F I reuse) (Framed.result program F r) ∧
      (Framed.result program F r).output=I.visible.map (fun p => shift F (loc.locate p)) ∧
      (Framed.result program F r).time≤112*(I.left.length+I.right.length)+94 ∧
      (Framed.result program F r).peak≤4*(I.left.length+I.right.length)+3+F.keys.card ∧
      ((Framed.result program F r).state.heap.keys.card≤3*(I.left.length+I.right.length)+3+F.keys.card) ∧
      ∀p∈I.visible,program.read (Framed.result program F r).state (shift F (loc.locate p))=some p := by
  obtain ⟨⟨r,ev⟩,post⟩ := TwoSource.create I legal reuse policy
  obtain ⟨loc,bs,rep,_,_,out,time,peak,size⟩ := post _ ev
  refine ⟨r,loc,bs,rep,create_start F I reuse ▸ Framed.evaluates program F ev,by simp [Framed.result,out,List.map_map,Function.comp_def],time,
    Nat.add_le_add_right peak _,(place_size F r.state.heap).trans_le (Nat.add_le_add_right size _),?_⟩
  intro q hq
  obtain ⟨a,⟨d,h,eq⟩,base⟩ := TwoSource.deref rep hq
  exact Framed.read program F (Option.bind_eq_some_iff.mpr ⟨a,base,eq ▸ TwoSource.stored rep h⟩)

theorem replace (F : Frame) (s : program.machine.State) (I : Inputs) (loc : LocatorTable) (bs : Bases)
    (rep : Native.Rep s I loc bs) (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L)
    (reuse : Point→Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → bs.owns I q i) :
    let I' := I.replace d p L
    ∃ r next bases,Native.Rep r.state I' next bases ∧
      program.evaluates (replaceEntry F (placeState F s) d (shift F (loc.locate p)) L reuse) (Framed.result program F r) ∧
      (Framed.result program F r).output=(I.report I').map (fun q => shift F (next.locate q)) ∧
      (∀ q∈I.visible,q∈I'.visible → shift F (next.locate q)=shift F (loc.locate q)) ∧
      (Framed.result program F r).time≤136*(1+I.left.length+I.right.length+L.length) ∧
      (Framed.result program F r).peak≤5*(1+I.left.length+I.right.length+L.length)+F.keys.card ∧
      ∀q∈I'.visible,program.read (Framed.result program F r).state (shift F (next.locate q))=some q := by
  obtain ⟨⟨r,ev⟩,post⟩ := TwoSource.replace s I loc bs rep d p L legal reuse policy
  obtain ⟨next,bases,nextRep,_,stable,_,out,time,peak⟩ := post _ ev
  refine ⟨r,next,bases,nextRep,replace_start F s d _ L reuse ▸ Framed.evaluates program F ev,
    by simp [Framed.result,out,List.map_map,Function.comp_def],fun q h seen => congrArg _ (stable _ h seen),time,Nat.add_le_add_right peak _,?_⟩
  intro q seen
  obtain ⟨a,⟨b,mem,eq⟩,base⟩ := TwoSource.deref nextRep seen
  exact Framed.read program F (Option.bind_eq_some_iff.mpr ⟨a,base,eq ▸ TwoSource.stored nextRep mem⟩)

end DCH.Merger.Physical.TwoSource.Hosted
