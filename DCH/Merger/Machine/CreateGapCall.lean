module

public import DCH.Merger.Machine.CreateGapProgram

/-! A single evaluated creation call returns the visible public handle
packet and its resident gap archive in linear time and space. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode BridgeCode.Capture
open scoped Classical

def work (n v : ℕ) := 134*n+117+initCost v+1+initTime v

set_option maxRecDepth 12000 in
theorem create_call (m : Memory) (extra : Fin 182 → Word) (I : Inputs) (ok : I.Legal) (gp : GeneralPosition I.points)
    {g : Bool} (split : Separated (I.side g).toFinset (I.side (!g)).toFinset)
    (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    let s := (⟨m.regs,m.heap⟩ : Store 10 9).extend extra
    ∃ (res : CallResult (interface create).machine.State) (loc : Point→ℕ) (room : Point→Bool→ℕ),
      (interface create).evaluates (create.state create.first s) res ∧ Image res.state.heap I A B loc room ∧
      res.output=I.visible.map loc ∧ res.time≤work (A.length+B.length) I.visible.length ∧
      res.peak≤m.heap.keys.card+4*(A.length+B.length)+3 ∧
      res.state.heap.keys.card≤m.heap.keys.card+A.length+B.length+3+2*(Rooms.selectedCells A B).length := by
  obtain ⟨u,h,loc,room,ids,run,p,space⟩ := resident_packet m extra I ok A B lhs rhs a b nd pa pb
  obtain ⟨t,k,init,al,packet,img,keys⟩ := initialize_run u p gp split
  have combined := Routine.seq_runs 5 run init
  have size := run.output_size
  obtain ⟨pc,halt,walk⟩ := combined
  obtain ⟨full,steps,high⟩ := walk.call halt
  let res : CallResult (interface create).machine.State := ⟨{create.state pc t with heap:=k},I.visible.map loc,full.time,full.space⟩
  refine ⟨res,loc,room,?_,img,rfl,steps,high.trans (max_le (le_refl _) size),?_⟩
  · exact ⟨_,full,⟨ids,packet,al.nodup,by
      exact congrArg (fun (z : Storage) => ({create.state pc t with heap:=z} : (interface create).machine.State)) al.erase.symm⟩,rfl,rfl⟩
  · change k.keys.card≤_;rw [keys];exact space

def coefficient := 134+rowStep.cost+markStep.cost+4+(step.cost+2)+work 0 0

theorem work_linear (n v : ℕ) (visible : v≤n) : work n v≤coefficient*(1+n) := by
  have init := init_affine v
  have a := Nat.mul_le_mul_right (rowStep.cost+2+(markStep.cost+2)) visible
  have b := Nat.mul_le_mul_right (step.cost+2) visible
  unfold work coefficient
  simp only [work,initTime,Nat.zero_mul,Nat.mul_add,Nat.mul_one,add_zero] at *
  nlinarith only [init,a,b,Nat.zero_le (n*initCost 0),Nat.zero_le (n*enter.cost),Nat.zero_le (n*sample.cost),
    Nat.zero_le (n*face.cost),Nat.zero_le (n*recordBridge.cost)]

end DCH.Merger.Physical.PaperReplace.GapCreate
