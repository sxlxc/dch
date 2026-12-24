module
public import DCH.Unified.Merger.SpineCore.Finalize
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical


open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate
open TieBookWrapper (Returned values)

def initSpineRoutine : Routine R_core 10 := Init.initSpine
def createSpineCoreRoutine : Routine R_core 10 :=
  .seq (Bands.pin 8) createCoreRoutine initSpineRoutine

opaque createAllowance : {n : ℕ // C_create + 1 + Init.initRate ≤ n} :=
  ⟨_,le_rfl⟩
def C_spine_create := createAllowance.val

private theorem budget {a b C w k n f m : ℕ}
    (bound : a+1+b ≤ C) (pos : 1 ≤ n) (sz : m ≤ a*n+f) (paid : w+k ≤ a*n) :
    max (a*n+f) m ≤ C*n+f ∧ w+1+b*n+k ≤ C*n := by
  have h := Nat.mul_le_mul_right n bound
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at h
  omega

private theorem extend {d : Directory} {s y : Bank} {r k w rate C : ℕ} {u : Name}
    {I : Inputs} {g f : Heap} {P : Routine R_core 10}
    (lim : rate + 1 + Init.initRate ≤ C)
    (go : P.Runs s y w (rate * volume I + f.keys.card))
    (cur : (small y).reg 9 = .ptr r) (rep : InitialRep d r I u k g)
    (report : Returned (values d I ∅ u) y.heap g f ((small y).reg 0) I.visible)
    (paid : w + k ≤ rate * volume I) :
    ∃ t r u k h w, (Routine.seq (Bands.pin 8) P initSpineRoutine).Runs s t w
        (C * volume I + f.keys.card) ∧
      (small t).reg 9 = .ptr r ∧ SpineCoreRep d r I ∅ u k h ∧
      Returned (values d I ∅ u) t.heap h f ((small t).reg 0) I.visible ∧
      w + k ≤ C * volume I := by
  obtain ⟨x,base,tab,live,logic,dir,cost,initial⟩ := rep.layout
  obtain ⟨a,eq,sep,off,tape⟩ := report.parts
  obtain ⟨sp,af⟩ := Split.swap ⟨eq,sep⟩ off
  obtain ⟨t,h,run,out,overlay,hdr,p,q⟩ := Init.initSpine_runs (s:=y) live logic initial sp cur
  obtain ⟨final,hf⟩ := out.swap af
  have cap := budget lim (by unfold volume;omega) go.output_size paid
  exact ⟨t,r,u,k,h,_,(Routine.seq_runs (Bands.pin 8) go run).mono le_rfl cap.1,q,
    ⟨x,base,tab,g,live,logic,dir,cost,overlay,hdr⟩,⟨a,final.eq,final.sep,hf,by rw [p];exact tape⟩,
    cap.2⟩

theorem createSpineCore_runs (d : Directory) (I : Inputs) (s : Store R_core 10)
    (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : s.heap = f) (ds : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t r u k h w, createSpineCoreRoutine.Runs s t w (C_spine_create * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr r ∧ SpineCoreRep d r I ∅ u k h ∧
      Returned (values d I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      w + k ≤ C_spine_create * volume I := by
  obtain ⟨y,r,u,k,g,w,go,cur,rep,report,paid⟩ :=
    createInitial_runs d I s f a b legal heap ds left right na nb
  exact extend createAllowance.property go cur rep report paid

end DCH.Unified.Merger.SpineCore
