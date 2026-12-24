module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowProbe
import Mathlib.Tactic

/-! Follow actual pointers outwards until the first guard at or below the left threshold and the first guard above the right threshold. Every inspected head incurs a test. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def advance (right : Bool) : Code := .seq (load (scanReg right) (edgeField right) (scanReg right)) (probe right)
def loop (right : Bool) := Routine.repeatWhile (.less 19 178) 5 ((advance right).code 5)
def seek (right : Bool) := Routine.seq 5 ((probe right).code 5) (loop right)

theorem run_loop (s : Mem) (right : Bool) (loc : Point→ℕ) (x : ℝ) (zs : List Point)
    (links : Links s.heap (edgeField right) (zs.map loc) .nil) (cols : ∀p∈zs,Column s.heap (loc p) p)
    (at_ : s.reg (scanReg right)=wingEnd loc zs) {a : ℝ} (hp : 0<a)
    (col : s.reg (boundReg right)=.scalar (x*a)) (den : s.reg (denReg right)=.scalar a) (null : s.reg 5=.nil)
    (zero : s.reg 19=.scalar 0) (bit_in : s.reg 178=flag right x zs) :
    let part := MarkerGap.readWhile (accept right x) zs
    ∃t,(loop right).Runs s t (15*part.taken.length+1) s.size ∧ t.heap=s.heap ∧
      t.reg (scanReg right)=wingEnd loc part.rest ∧ ∀i : Reg,i∉wingRegs right → t.reg i=s.reg i := by
  induction zs generalizing s with
  | nil =>
    have off : (Comparison.less 19 178).target s=some false := by norm_num [Comparison.target,zero,bit_in,flag]
    exact ⟨s,by simpa [loop,MarkerGap.readWhile] using (Routine.while_done (reg:=5) (body:=(advance right).code 5) off),rfl,at_,fun _ _ => rfl⟩
  | cons q qs ih =>
    have value : flag right x (q::qs)=.scalar (if accept right x q then 1 else 0) := rfl
    cases h : accept right x q with
    | false =>
      have off : (Comparison.less 19 178).target s=some false := by norm_num [Comparison.target,zero,bit_in,value,h]
      exact ⟨s,by simpa [loop,MarkerGap.readWhile,h] using (Routine.while_done (reg:=5) (body:=(advance right).code 5) off),rfl,by simpa [MarkerGap.readWhile,h] using at_,fun _ _ => rfl⟩
    | true =>
      have on : (Comparison.less 19 178).target s=some true := by norm_num [Comparison.target,zero,bit_in,value,h]
      let a := s.put (scanReg right) (wingEnd loc qs)
      have rd : (load (scanReg right) (edgeField right) (scanReg right) : Code).exec s=some a := read_exec at_ links.1
      have safe (i : Reg) (m : i∉wingRegs right) : a.reg i=s.reg i :=
        Function.update_of_ne (fun (e : i=scanReg right) => m (by simp [wingRegs,e])) ..
      have next : a.reg (scanReg right)=wingEnd loc qs := by simp [a,Store.put]
      obtain ⟨b,code,heap,bit,regs⟩ := probe_exec a right loc x qs (fun p m => cols p (.tail _ m)) next hp
        ((safe _ (by cases right <;> decide)).trans col) ((safe _ (by cases right <;> decide)).trans den) ((safe _ (by cases right <;> decide)).trans null)
      have step : (advance right).exec s=some b := by simp only [advance,Script.exec,rd,Option.bind_some,code]
      have held (i : Reg) (m : i∉wingRegs right) : b.reg i=s.reg i := (regs i (fun e => m (by simp [wingRegs,e])) (fun e => m (by simp [wingRegs,e]))
        (fun e => m (by simp [wingRegs,e]))).trans (safe i m)
      obtain ⟨t,trace,endHeap,dst,keep⟩ := ih b (heap ▸ links.2) (fun p m => heap ▸ cols p (.tail _ m))
        ((regs _ (by cases right <;> decide) (by cases right <;> decide) (by cases right <;> decide)).trans next) ((held _ (by cases right <;> decide)).trans col) ((held _ (by cases right <;> decide)).trans den)
        ((held _ (by cases right <;> decide)).trans null) ((held _ (by cases right <;> decide)).trans zero) bit
      have sz : b.size=s.size := congrArg (fun h => h.keys.card) heap
      refine ⟨t,(Routine.while_step on ((advance right).sound 5 step).1 trace).mono ?_ (by simp [sz]),endHeap.trans heap,
        by simpa [MarkerGap.readWhile,h] using dst,fun i m => (keep i m).trans (held i m)⟩
      simp only [MarkerGap.readWhile,h,ite_true,List.length_cons,Nat.mul_add]
      have bound : (advance right).cost≤13 := by cases right <;> decide
      omega

theorem run_seek (s : Mem) (right : Bool) (loc : Point→ℕ) (x : ℝ) (zs : List Point)
    (links : Links s.heap (edgeField right) (zs.map loc) .nil) (cols : ∀p∈zs,Column s.heap (loc p) p)
    (at_ : s.reg (scanReg right)=wingEnd loc zs) {a : ℝ} (hp : 0<a)
    (col : s.reg (boundReg right)=.scalar (x*a)) (den : s.reg (denReg right)=.scalar a) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let part := MarkerGap.readWhile (accept right x) zs
    ∃t,(seek right).Runs s t (15*part.visits) s.size ∧ t.heap=s.heap ∧
      t.reg (scanReg right)=wingEnd loc part.rest ∧ ∀i : Reg,i∉wingRegs right → t.reg i=s.reg i := by
  obtain ⟨u,code,heap,bit_in,regs⟩ := probe_exec s right loc x zs cols at_ hp col den null
  obtain ⟨t,loop_,endHeap,ret,held⟩ := run_loop u right loc x zs (heap ▸ links) (heap ▸ cols)
    ((regs _ (by cases right <;> decide) (by cases right <;> decide) (by cases right <;> decide)).trans at_) hp
    ((regs _ (by cases right <;> decide) (by cases right <;> decide) (by cases right <;> decide)).trans col)
    ((regs _ (by cases right <;> decide) (by cases right <;> decide) (by cases right <;> decide)).trans den)
    ((regs 5 (by decide) (by decide) (by decide)).trans null) ((regs 19 (by decide) (by decide) (by decide)).trans zero) bit_in
  have full := Routine.seq_runs 5 ((probe right).sound 5 code).1 loop_
  have sz : u.size=s.size := congrArg (fun h => h.keys.card) heap
  refine ⟨t,full.mono ?_ (by simp [sz]),endHeap.trans heap,ret,?_⟩
  · have visits := (MarkerGap.readWhile_cost (accept right x) zs).2
    have check : (probe right).cost≤13 := by cases right <;> decide
    omega
  · intro i m
    exact (held i m).trans (regs i (fun e => m (by simp [wingRegs,e])) (fun e => m (by simp [wingRegs,e])) (fun e => m (by simp [wingRegs,e])))

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
