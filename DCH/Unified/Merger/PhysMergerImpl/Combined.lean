module

public import DCH.Unified.Merger.PhysMergerImpl.Routed
public import DCH.Unified.Merger.PhysMergerImpl.Mutation
public import DCH.Unified.Merger.PhysMergerImpl.Peel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical


open MergerInit (source)

def saveArgs : Step regs 10 := .seqList [.copy 0 16,.copy 1 17,.copy 9 18]
def loadArgs : Step regs 10 := .seqList [.copy 16 0,.copy 17 1,.copy 18 9]
def changeBoth (side : Bool) : Code :=
  .seq 8 (saveArgs.toRoutine 8) (.seq 8 ((Link.routed side).bank 64)
    (.seq 8 (loadArgs.toRoutine 8) (changeSource side)))

variable {d d' : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {s : State} {ads : List ℕ}
    {owned frame : Rows 10}

/-- Intermediate state after the two physical splices. Both search
chains are part of the frame of the source splice. The old index still
needs its certificate and visibility updates. -/
def Both (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable) (phi : ℕ)
    (side : Bool) (p : Point) (L : List Point) (owned frame : Rows 10) (t : State) :=
  ∃ g y xs other ys, (other ∪ g).Disjoint frame ∧ (other ∪ g).Disjoint y ∧
    other.Disjoint g ∧ Bypass.Paired g (source (I.replace side p L) side) xs ∧
    Bypass.Paired other (source I (!side)) ys ∧
    Link.Rest d dir I loc phi side xs (other ∪ y) ∧
    ((other ∪ g) ∪ y).keys.card + 1 = owned.keys.card + L.length ∧
    ChangedSource d I loc side p L y ((other ∪ g) ∪ frame) t

theorem changeBoth_runs (rep : PhysRep d dir I loc phi owned)
    (same : ∀ q ∈ I.points, d'.base q = d.base q) (edit : LegalReplace I side p L)
    (heap : s.heap = owned ∪ frame) (sep : owned.Disjoint frame)
    (stored : DirStored10 d' frame (I.points ∪ L.toFinset))
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d' frame (s.reg 1) L ads) :
    ∃ t, (changeBoth side).Runs s t
        (20*(I.left.length+I.right.length)+71*L.length+171) (s.size+3*L.length) ∧
      t.reg 9 = .ptr dir ∧ Both d' dir I loc phi side p L owned frame t := by
  let u := ((s.put 16 (s.reg 0)).put 17 (s.reg 1)).put 18 (s.reg 9)
  have save : (saveArgs.toRoutine 8).Runs s u 5 s.size :=
    (Step.sound _ _ (by simp +decide [saveArgs,Step.seqList,Step.exec,u,Store.put])).1
  have keep (i : Fin 16) : (u.base (K:=64)).reg i = s.reg (Fin.castAdd 64 i) := by
    have apart (j : Fin regs) (bound : 16 ≤ j.val) : Fin.castAdd 64 i ≠ j := by
      intro e
      have eq : i.val = j.val := congrArg Fin.val e
      omega
    change u.reg _ = _
    simp only [u,Store.put,Function.update_of_ne (apart 18 (by decide)),Function.update_of_ne (apart 17 (by decide)),
      Function.update_of_ne (apart 16 (by decide))]
  obtain ⟨v,g,rest,xs,victim,first,hv,df,gr,_,_,_,live,old,inside,count⟩ :=
    Link.routed_runs (s:=u.base (K:=64)) (rep.rep_congr_dir same) edit heap sep
      ((keep 0).trans cur) ((keep 9).trans top) stored (by rw [keep];exact pkt)
  let extra := u.extra (R:=16) (K:=64)
  have lift := (Link.routed side).bank_runs extra first
  unfold extra at lift
  rw [Store.extend_base] at lift
  let z := v.extend extra
  let y := ((z.put 0 (s.reg 0)).put 1 (s.reg 1)).put 9 (s.reg 9)
  have high (i : Fin 64) : z.reg (Fin.natAdd 16 i) = u.reg (Fin.natAdd 16 i) := by
    simp [z,Store.extend,extra,Store.extra]
  have a : z.reg 16 = s.reg 0 := (high 0).trans (by simp +decide [u,Store.put])
  have b : z.reg 17 = s.reg 1 := (high 1).trans (by simp +decide [u,Store.put])
  have c : z.reg 18 = s.reg 9 := (high 2).trans (by simp +decide [u,Store.put])
  have load : (loadArgs.toRoutine 8).Runs z y 5 z.size :=
    (Step.sound _ _ (by simp +decide [loadArgs,Step.seqList,Step.exec,a,b,c,y,Store.put])).1
  obtain ⟨gf,rf⟩ := rows_disjoint_union_left.mp df
  have hy : y.heap = rest ∪ (g ∪ frame) := by
    change v.heap = _
    rw [hv,rows_union_comm gr,rows_union_assoc]
  obtain ⟨other,index,ys,split,oi,pair,idx,_⟩ := old.peel inside
  rw [split] at gr rf hy old count
  obtain ⟨go,gi⟩ := rows_disjoint_union_right.mp gr
  obtain ⟨ofr,ifr⟩ := rows_disjoint_union_left.mp rf
  have og := rows_disjoint_comm go
  have dis := rows_disjoint_union_left.mpr ⟨ofr,gf⟩
  have keep := rows_disjoint_union_left.mpr ⟨oi,gi⟩
  rw [rows_union_comm oi,rows_union_assoc,← rows_union_assoc other g frame] at hy
  have sizeEq : ((other ∪ g) ∪ index).keys.card + 1 = owned.keys.card + L.length := by
    rw [rows_union_card keep,rows_union_card og]
    rw [rows_union_card gr,rows_union_card oi] at count
    omega
  obtain ⟨t,second,ptr,post⟩ := changeSource_runs idx edit hy
    (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm keep,ifr⟩) (extendDir dis stored)
    (by simp [y,Store.put,top]) (by simp +decide [y,Store.put,cur])
    (Link.extendPacket dis (by rw [show y.reg 1 = s.reg 1 by simp +decide [y,Store.put]];exact pkt))
  have bound : (I.side side).length ≤ I.left.length + I.right.length := by
    cases side <;> simp [Inputs.side]
  have size : z.size ≤ s.size+L.length := first.output_size
  have sy : y.size = z.size := rfl
  have su : (u.base (R:=16) (K:=64)).size = s.size := rfl
  exact ⟨t,(Routine.seq_runs 8 save (Routine.seq_runs 8 lift
    (Routine.seq_runs 8 load second))).mono (by omega) (by omega),
    ptr,g,index,xs,other,ys,dis,keep,og,live,pair,old,sizeEq,post⟩

end DCH.Unified.Merger.PhysMergerImpl
