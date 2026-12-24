module

public import DCH.Unified.Merger.MergerInit.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Pipeline

abbrev Count := 48+BuildRegs
def port (i : Fin 48) := Fin.castAdd BuildRegs i
def archive (i : Fin Packed.Size) := Banks.right 48 BuildRegs (saved i)
def temp := rightSlots 48 scratchSlots
def stage := Banks.feed initSourcesRoutine assemble 9 buildRoot

structure Pending (d : Directory) (I : Inputs) (frame : Rows 10)
    (r : Fin Count → Word) (h : Rows 10) : Prop where
  geom : Family.Geometry I
  rows : ∃ root loc base extra out ads,
    r (port 9) = .ptr root ∧ Sources d root I loc base ∧
    Packed.Lists ∅ extra (Packed.view I (fun i => r (archive i))) ∧
    base.Disjoint extra ∧ h = base ∪ extra ∪ (out ∪ frame) ∧
    (base ∪ extra).Disjoint (out ∪ frame) ∧ out.Disjoint frame ∧
    out.keys = ads.toFinset ∧ ads.Nodup ∧
    ReportPacket10 d out loc (r (port 0)) I.visible ads

structure Staged (d : Directory) (I : Inputs) (frame : Rows 10) (s : Store Count 10) : Prop where
  rows : ∃ h, Pending d I frame s.reg h ∧ Piles h s.heap (heads s.reg temp)

theorem restrict {d : Directory} {h g : Rows 10} {loc : LocatorTable} {w : Word}
    {ps : List Point} {ads : List ℕ} (p : ReportPacket10 d h loc w ps ads)
    (inc : ∀ a ∈ ads, g.lookup a = h.lookup a) : ReportPacket10 d g loc w ps ads := by
  induction ps generalizing w ads with
  | nil => cases ads <;> exact p
  | cons q qs ih =>
    cases ads with
    | nil => contradiction
    | cons a ids =>
      obtain ⟨z,row,l,b,r,tail⟩ := p
      exact ⟨z,row,(inc a List.mem_cons_self).trans l,b,r,ih tail (fun i m => inc i (.tail _ m))⟩

private theorem collect {d : Directory} {I : Inputs} {base out frame : Rows 10}
    {root : ℕ} {loc : LocatorTable} {ads : List ℕ} (u : Init.State) (v : Store BuildRegs 10)
    (eq : u.heap = base ∪ out ∪ frame)
    (df : base.Disjoint frame) (ofr : out.Disjoint frame) (dis : base.Disjoint out)
    (keys : out.keys = ads.toFinset) (nd : ads.Nodup) (ptr : u.reg 9 = .ptr root)
    (src : Sources d root I loc base) (pkt : ReportPacket10 d u.heap loc (u.reg 0) I.visible ads)
    (a : Assembled I v u.heap) :
    Staged d I frame (Banks.store u.reg v.reg v.heap) := by
  obtain ⟨e,de,l,p⟩ := a.rows
  rw [eq,rows_union_assoc,rows_disjoint_union_right] at de
  refine ⟨e ∪ u.heap,⟨a.geom,root,loc,base,e,out,ads,(Banks.left_reg ..).trans ptr,src,?_,
    rows_disjoint_comm de.1,?_,rows_disjoint_union_left.mpr
      ⟨rows_disjoint_union_right.mpr ⟨dis,df⟩,de.2⟩,ofr,keys,nd,?_⟩,?_⟩
  · simp only [archive,Banks.right_reg];exact l
  · rw [eq,rows_union_assoc base,← rows_union_assoc,rows_union_comm de.1]
  · rw [port,Banks.left_reg]
    apply restrict pkt
    intro i m
    have mem : i ∈ out := Finmap.mem_keys.mp (by rw [keys];exact List.mem_toFinset.mpr m)
    rw [eq,rows_union_comm dis,rows_union_assoc,Finmap.lookup_union_left mem]
  rw [temp,heads_right];exact p

private theorem cost (a n k q p : ℕ) (le : k+q ≤ 450*n) (hp : p ≤ (n-1)*4) (pos : 0 < n) :
    k+1+(1+1+a*n)+p ≤ (a+460)*n := by rw [Nat.add_mul];omega

theorem stage_runs (d : Directory) (I : Inputs) (s : Store Count 10) (frame : Rows 10)
    (aa bb : List ℕ) (legal : I.Legal) (heap : s.heap = frame)
    (dir : DirStored10 d frame I.points) (left : Packet10 d frame (s.reg (port 0)) I.left aa)
    (right : Packet10 d frame (s.reg (port 1)) I.right bb) :
    let n := 1+I.left.length+I.right.length
    ∃ t k, stage.Runs s t k (1066*n+frame.keys.card) ∧
      Staged d I frame t ∧ k + initPotential I ≤ ((((2*dirRate+3)+(82*Renew.localRate+13)+10)+(2*(4*symCmpXClock+4700)+1)+14)+460)*n := by
  let u := s.base (R:=48) (K:=BuildRegs)
  let b := s.extra (R:=48) (K:=BuildRegs)
  obtain ⟨v,base,out,root,loc,k,ads,go,eq,df,ofr,dis,keys,nd,ptr,src,_,pkt,le⟩ :=
    initSourcesRoutine_runs d I u frame aa bb legal heap dir left right
  have inc : Seed.Contains base v.heap := by
    rw [eq,rows_union_assoc];exact fun _ _ l => (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l)).trans l
  let w := Store.put (F:=10) ⟨b,v.heap⟩ buildRoot (v.reg 9)
  obtain ⟨t,run,a⟩ := assemble_runs w legal src inc (by simp [w,Store.put,ptr])
  have both := Banks.feed_runs (b:=b) 9 buildRoot go run
  rw [show Banks.store u.reg b u.heap = s from Store.extend_base _] at both
  have sw : w.size = v.size := rfl
  have := go.output_size
  refine ⟨_,_,both.mono le_rfl (by omega),collect v t eq df ofr dis keys nd ptr src pkt a,?_⟩
  exact cost (((2*dirRate+3)+(82*Renew.localRate+13)+10)+(2*(4*symCmpXClock+4700)+1)+14) _ _ _ _ le ((initPotential_le I).trans (by omega)) (by omega)

end Pipeline
end DCH.Unified.Merger.MergerInit
