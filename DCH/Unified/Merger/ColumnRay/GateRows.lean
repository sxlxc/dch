module
public import DCH.Unified.Merger.ColumnRay.PaddedBuild
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open CertRefine.PerturbBridge (guardPt)
namespace GateExample

def west : Loc := ⟨0,none,2,4,true,guardPt .gate false,none,none⟩
def east : Loc := ⟨1,none,3,5,true,guardPt .gate true,none,none⟩
def rowW := locRow west .nil (.ptr 1) .nil .nil
def rowE := locRow east (.ptr 0) .nil .nil .nil
def rows : Rows := ((((∅ : Rows).insert 0 rowW).insert 1 rowE).insert 2
  (cached west)).insert 3 (cached east)
def start : StoreCol := (⟨fun _ => .nil,rows⟩ : StoreCol).put (port 31) (.ptr 0)

theorem prepared :
    ∃ t, preparePads.Runs start t 109 start.size ∧ t.heap = rows ∧
      (low t).reg 31 = (low t).reg 30 ∧
      Slots.read ⟨none,some west,none,some east⟩
        (bankRegs t 16) (bankRegs t 17) (bankRegs t 18) (bankRegs t 19) := by
  let s := low start
  have ptr : s.reg 31 = .ptr west.addr := by simp [s,Fusion.reg_low,start,Store.put,west]
  have stop : s.reg 30 = .nil := by
    simp [s,Fusion.reg_low,start,Store.put,Fusion.ports (i:=30) (j:=31) (by decide)]
  let u := (((((s.put 16 .nil).put 17 .nil).put 18 .nil).put 19 .nil).put
    20 (s.reg 31)).put 21 (s.reg 31)
  have init : (peelInit.toRoutine 27).Runs s u 11 start.size :=
    (Step.sound _ _ (by simp +decide [peelInit,Step.seqList,Step.exec,u,Store.put])).1
  have fit : (initialPeel (.ptr west.addr)).fits u := ⟨⟨rfl,rfl,rfl,rfl⟩,ptr,ptr⟩
  have a : rows.lookup west.addr = some rowW := by simp [rows,west]
  have b : rows.lookup east.addr = some rowE := by simp [rows,east]
  have ca : Shadow.Cache rows west := by simp [Shadow.Cache,rows,west]
  have cb : Shadow.Cache rows east := by simp [Shadow.Cache,rows,east]
  have hw : West west := by norm_num [West,pad,west,guardPt,boundaryIdx]
  have he : East east := by norm_num [East,pad,east,guardPt,boundaryIdx]
  obtain ⟨y,one,hy,fy,py,sy⟩ := peel_read (s:=u) (v:=west) (vs:=[east])
    a rfl rfl ca ptr fit (.inl hw)
  have ry : y.heap = rows := hy
  obtain ⟨z,two,hz,fz,pz,sz⟩ := peel_read (s:=y) (v:=east) (vs:=[])
    (ry.symm ▸ b) rfl rfl (ry.symm ▸ cb) py fy (.inr (.inr he))
  have ne : u.reg 31 ≠ u.reg 30 := by change s.reg 31 ≠ s.reg 30;rw [ptr,stop];simp
  have ne' : y.reg 31 ≠ y.reg 30 := by rw [py,sy];change Word.ptr 1 ≠ s.reg 30;rw [stop];simp
  have loop : peelLoop.Runs u z 85 start.size := by
    have done : z.reg 31 = z.reg 30 := pz.trans (sz.trans (sy.trans stop)).symm
    exact (whileNeq_step ne one (whileNeq_step ne' two (whileNeq_done done))).mono le_rfl
      (by simp [Store.size,hz,hy];exact le_rfl)
  obtain ⟨w,go,out,_⟩ := embed_runs (s:=start) (Routine.seq_runs 27 init loop)
  rw [←out] at fz
  obtain ⟨t,save,ht,slots,l,r⟩ := savePads_runs fz
  have hp : w.heap = rows := (congrArg Store.heap out).trans (hz.trans ry)
  have nw : ¬ West east := by norm_num [West,pad,east,guardPt,boundaryIdx]
  have ni : ¬ Inner east := by norm_num [Inner,pad,east,guardPt,boundaryIdx]
  simp only [Peel.add,ite_eq_left hw,ite_eq_right nw,ite_eq_right ni] at slots l r
  exact ⟨_,(Routine.seq_runs (port 27) go save).mono le_rfl (max_le (max_le le_rfl le_rfl)
    (show w.size ≤ start.size by rw [Store.size,hp];exact le_rfl)),ht.trans hp,l.trans r.symm,slots⟩

end GateExample
end DCH.Unified.Merger.ColumnRay
