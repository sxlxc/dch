module

public import DCH.Unified.Merger.MergerInit.Direction
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

abbrev BothRegs := DRegs+DRegs
def bothRoot := Fin.castAdd DRegs DRoot
def leftHead := Fin.castAdd DRegs DHead
def rightHead := Banks.right DRegs DRegs DHead
def leftMarkers := Fin.castAdd DRegs DMarkers
def rightMarkers := Banks.right DRegs DRegs DMarkers
def bothSlots := rightSlots DRegs DSlots ++ leftSlots DRegs DSlots
def bothDirections := Banks.feed (directionRoutine false) (directionRoutine true) DRoot DRoot

theorem bothDirections_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base : Rows 10} (s : Store BothRegs 10) (legal : I.Legal)
    (src : Sources d root I loc base) (inc : Seed.Contains base s.heap) (ptr : s.reg bothRoot = .ptr root) :
    let n := 1+I.left.length+I.right.length
    ∃ t, bothDirections.Runs s t ((2*dirRate+3)*n) (s.size+88*n) ∧
      Piles s.heap t.heap (heads t.reg bothSlots) ∧ t.reg bothRoot = .ptr root ∧
      Gaps.Records t.heap (t.reg leftHead) (initialBands I false) ∧
      Gaps.Records t.heap (t.reg rightHead) (initialBands I true) ∧
      Selection.Candidates t.heap (t.reg leftMarkers) (Ray.stream I false) ∧
      Selection.Candidates t.heap (t.reg rightMarkers) (Ray.stream I true) := by
  let u := s.base (R:=DRegs) (K:=DRegs)
  let b := s.extra (R:=DRegs) (K:=DRegs)
  obtain ⟨x,one,l,a,p,ml⟩ := directionRoutine_runs false u legal src inc ptr
  let v : DState := Store.put ⟨b,x.heap⟩ DRoot (x.reg DRoot)
  obtain ⟨y,two,r,c,_,mr⟩ := directionRoutine_runs true v legal src
    (fun _ _ lk => l.inc _ _ (inc _ _ lk)) (by simp [v,Store.put,p])
  have run := Banks.feed_runs (b:=b) DRoot DRoot one two
  rw [show Banks.store u.reg b u.heap = s from Store.extend_base _] at run
  have sz : u.size = s.size := rfl
  have sy : v.size = x.size := rfl
  have sx := one.output_size
  refine ⟨_,run.mono (by rw [Nat.add_mul (2*dirRate),Nat.mul_assoc 2];omega) (by omega),
    ?_,(Banks.left_reg ..).trans p,?_,?_,?_,?_⟩
  · change Piles s.heap y.heap (heads (Banks.store x.reg y.reg y.heap).reg (rightSlots DRegs DSlots) ++
      heads (Banks.store x.reg y.reg y.heap).reg (leftSlots DRegs DSlots))
    rw [heads_right,heads_left];exact r.append l
  · rw [leftHead,Banks.left_reg];exact a.mono r.inc
  · rw [rightHead,Banks.right_reg];exact c
  · rw [leftMarkers,Banks.left_reg];exact candidates_mono ml r.inc
  rw [rightMarkers,Banks.right_reg];exact mr

namespace Family
open Renew

abbrev Size := Renew.Regs + Renew.Regs
abbrev Bank := Store Size 10

def v0 : Fin Renew.Regs := Fin.castAdd _ (0 : Fin 16)
def b0 : Fin Renew.Regs := Banks.right 16 _ (Banks.right 16 _ (Fin.castAdd CreateRegs (0 : Fin 16)))
def cut : Fin Renew.Regs := Banks.right 16 _ (Banks.right 16 _ (port cOutFresh))
def lo (i : Fin Renew.Regs) := Fin.castAdd Renew.Regs i
def hi (i : Fin Renew.Regs) := Banks.right Renew.Regs Renew.Regs i

theorem unpack (s : Store Renew.Regs 10) :
    ∃ p : Init.Ports, p.regs s.heap = s.reg ∧ p.v 0 = s.reg v0 ∧ p.b 0 = s.reg b0 := by
  let v := s.base (R:=16) (K:=16+(16+CreateRegs))
  let w : Store (16+(16+CreateRegs)) 10 := ⟨s.extra,s.heap⟩
  let m := w.base (R:=16) (K:=16+CreateRegs)
  let z : Store (16+CreateRegs) 10 := ⟨w.extra,w.heap⟩
  let b := z.base (R:=16) (K:=CreateRegs)
  let d := z.extra (R:=16) (K:=CreateRegs)
  have one : Banks.store b.reg d s.heap = z := Store.extend_base _
  have two : Banks.store m.reg z.reg s.heap = w := Store.extend_base w
  have three : Banks.store v.reg w.reg s.heap = s := Store.extend_base _
  refine ⟨⟨v.reg,m.reg,b.reg,d⟩,?_,rfl,rfl⟩
  change (Banks.store v.reg (Banks.store m.reg (Banks.store b.reg d s.heap).reg s.heap).reg s.heap).reg = _
  rw [one,two,three]

theorem unpack_pair (s : Bank) :
    ∃ p q : Init.Ports, Banks.store (p.regs s.heap) (q.regs s.heap) s.heap = s ∧
      p.v 0 = s.reg (lo v0) ∧ p.b 0 = s.reg (lo b0) ∧
      q.v 0 = s.reg (hi v0) ∧ q.b 0 = s.reg (hi b0) := by
  let l := s.base (R:=Renew.Regs) (K:=Renew.Regs)
  let r : Store Renew.Regs 10 := ⟨s.extra,s.heap⟩
  obtain ⟨p,e,a,b⟩ := unpack l
  obtain ⟨q,f,c,d⟩ := unpack r
  refine ⟨p,q,?_,a,b,c,d⟩
  change Banks.store (p.regs l.heap) (q.regs r.heap) s.heap = s
  rw [e,f];exact Store.extend_base _

theorem stop_cut (x y z : Mem) (t : Renew.Machine) :
    Init.stop x y z t cut = t.reg cOutFresh := by
  simp [Init.stop,cut,port,args]

end Family

end DCH.Unified.Merger.MergerInit
