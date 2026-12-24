module

public import DCH.Unified.Merger.PosState.Publish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

open SmallSideMerger

/-- The low 16 registers belong to the converter. The public address is saved in 16. -/
def convertAtRoot : Routine 17 10 :=
  .seq 8 (convertToSmallRoutine.bank 1) (.seq 8 (rCopy 16 15) (Relocate.move.bank 1))

theorem convertAtRoot_runs (d : Directory) (dir : ℕ) (I : Inputs) (old : LocatorTable)
    (side : Bool) (p : Point) (L : List Point) (s : Store 17 10) (a frame : Rows 10)
    (v : Row) (A B : List Cell)
    (edit : LegalReplace I side p L) (small : SmallSide (I.replace side p L))
    (load : Loaded d (I.replace side p L) A B a) (heap : s.heap = a ∪ frame.insert dir v)
    (dis : a.Disjoint (frame.insert dir v)) (fresh : dir ∉ frame)
    (stored : DirStored10 d frame (I.replace side p L).points)
    (root : s.reg 16 = .ptr dir) (cur : s.reg 0 = head A) (other : s.reg 1 = head B)
    (mask : VisibleSet d frame I (I.replace side p L))
    (surv : Surviving I (I.replace side p L) old (A ++ B)) :
    let J := I.replace side p L
    ∃ t owned out loc work ads,
      convertAtRoot.Runs s t work
        (C_sm * (1 + I.left.length + I.right.length + L.length) + frame.keys.card + 1) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint frame ∧ out.Disjoint frame ∧
      owned.Disjoint out ∧ out.keys = ads.toFinset ∧ ads.Nodup ∧ t.reg 9 = .ptr dir ∧
      SmallRep d dir J loc owned ∧
      (∀ q ∈ I.visible, q ∈ J.visible → loc.locate q = old.locate q) ∧
      ReportPacket10 d t.heap loc (t.reg 0) (I.report J) ads ∧
      work ≤ C_sm * (1 + I.left.length + I.right.length + L.length) + 47 := by
  let J := I.replace side p L
  have away (q) (m : q ∈ J.points) : d.base q ≠ dir := by
    obtain ⟨_,l,_⟩ := stored.1 q m
    exact fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some l)
  have reads (q) (m : q ∈ J.points) :
      (frame.insert dir v).lookup (d.base q) = frame.lookup (d.base q) :=
    Finmap.lookup_insert_of_ne _ (away q m)
  have ds : DirStored10 d (frame.insert dir v) J.points :=
    ⟨fun q m => by rw [reads q m];exact stored.1 q m,stored.2⟩
  have marked : VisibleSet d (frame.insert dir v) I J :=
    fun q m => by rw [reads q m];exact mask q m
  obtain ⟨u,h,out,i,loc,k,ads,run,hu,df,ofr,sep,keys,nd,ptr,rep,stable,pkt,cost⟩ :=
    convertToSmallRoutine_runs d I old side p L (s.base (R:=16) (K:=1)) a _ A B edit small
      load heap dis ds cur other marked surv
  let w := u.extend (s.extra (R:=16) (K:=1))
  have lift := convertToSmallRoutine.bank_runs (s.extra (R:=16) (K:=1)) run
  rw [Store.extend_base,keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m))] at lift
  let z := w.put 15 (w.reg 16)
  have save : w.reg 16 = .ptr dir := by
    change w.reg (Fin.natAdd 16 (0 : Fin 1)) = _
    simp [w,Store.extend]
    exact root
  have low (j : Fin 16) : w.reg (Fin.castAdd 1 j) = u.reg j := by simp [w,Store.extend]
  have p9 : z.reg 9 = .ptr i := by
    rw [show z.reg 9 = w.reg 9 by simp +decide [z,Store.put]]
    exact (low 9).trans ptr
  have p0 : z.reg 0 = u.reg 0 := by
    rw [show z.reg 0 = w.reg 0 by simp +decide [z,Store.put]]
    exact low 0
  obtain ⟨t,g,go,ht,gf,of',gs,top,small',packet⟩ := Relocate.publish_runs
    (s:=z.base (R:=16) (K:=1)) rep hu df ofr sep keys p9
    (by change z.reg 15 = _;simp [z,Store.put,save]) fresh away
    (by change ReportPacket10 d u.heap loc (z.reg 0) _ _;rw [p0];exact pkt)
  have last := Relocate.move.bank_runs (z.extra (R:=16) (K:=1)) go
  rw [Store.extend_base] at last
  have endp (j : Fin 16) : (t.extend (z.extra (R:=16) (K:=1))).reg (Fin.castAdd 1 j) =
      t.reg j := by simp [Store.extend]
  have sz : w.size ≤ C_sm * (1+I.left.length+I.right.length+L.length)+
      (frame.keys.card+1) := lift.output_size
  have zw : (z.base (R:=16) (K:=1)).size = w.size := rfl
  refine ⟨_,g,out,loc,_,ads,(Routine.seq_runs 8 lift (Routine.seq_runs 8
    (rCopy_runs w 16 15) last)).mono le_rfl (by omega),ht,gf,of',gs,keys,nd,
    (endp 9).trans top,small',stable,?_,by omega⟩
  rw [show (t.extend (z.extra (R:=16) (K:=1))).reg 0 = t.reg 0 from endp 0]
  exact packet

end DCH.Unified.Merger.PosState
