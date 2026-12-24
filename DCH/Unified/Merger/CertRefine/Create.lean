module

public import DCH.Unified.Merger.CertRefine.Initial
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical
open DCH.JoinDelete.Physical (Directory)
open DCH.Unified.JoinDelete
open scoped Classical

def createMergerCoreRoutine : Program :=
  .seq 8 loadRoutine (.seq 8 staticMergeRoutine
    (.seq 8 (publish.toRoutine 8) (buildReportPacketRoutine 5)))

theorem createMergerCoreRoutine_runs (d : Directory) (I : Inputs) (s : Mem)
    (frame : Rows 10) (aa bb : List ℕ)
    (legal : I.Legal) (heap : s.heap = frame) (dir : DirStored10 d frame I.points)
    (left : Packet10 d frame (s.reg 0) I.left aa) (right : Packet10 d frame (s.reg 1) I.right bb) :
    ∃ t owned outRows root loc outAddrs,
      createMergerCoreRoutine.Runs s t (140 * (1 + I.left.length + I.right.length))
        (frame.keys.card + 4 * (1 + I.left.length + I.right.length)) ∧
      t.heap = owned ∪ outRows ∪ frame ∧ owned.Disjoint frame ∧ outRows.Disjoint frame ∧
      owned.Disjoint outRows ∧ outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg 9 = .ptr root ∧ CoreRep d root I loc owned ∧
      ReportPacket10 d t.heap loc (t.reg 0) I.visible outAddrs := by
  subst frame
  obtain ⟨u,a,A,B,load,ua,da,h,cur,other,acc,nil,la,lb⟩ := loadRoutine_runs s dir left right
  obtain ⟨pa,pb,sz,unique,based,mem⟩ := h.info
  have lenA : A.length = I.left.length := by simpa using congrArg List.length pa
  have lenB : B.length = I.right.length := by simpa using congrArg List.length pb
  have ordA : (A.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1) := by
    rw [pa,legal.1]; exact (upperChain_increasing _).imp fun lt => lt.le
  have ordB : (B.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1) := by
    rw [pb,legal.2]; exact (upperChain_increasing _).imp fun lt => lt.le
  obtain ⟨ca,cb,links⟩ := h.chains da dir
  rw [← ua] at ca cb links
  obtain ⟨v,b,out,scan,vb,db,chg,source,top,sub,vis,save⟩ :=
    staticMergeRoutine_runs u a s.heap A B ua da ca cb cur other acc nil unique
      ordA ordB (fun c m => (mem c m).1) links
  rw [pa,pb] at vis
  change out.map Cell.point = I.visible at vis
  obtain ⟨z,i,pub,zh,free,dz,root,first⟩ := publish_runs v vb db
    ((save 11 (by decide)).trans la) ((save 10 (by decide)).trans lb) top
  let owned := b.insert i (directoryRow (head A) (head B) (head out))
  have inc (c) (m : c ∈ out) : c.addr ∈ b :=
    Finmap.mem_keys.mp (chg.1.symm ▸ (mem c (sub m)).1)
  have ownSrc : Copy.Source owned (.report 5) out := by
    apply reportSource_mono source
    intro c m
    have ne : c.addr ≠ i := fun e => free (e ▸ inc c m)
    rw [vb,Finmap.lookup_union_left (inc c m),Finmap.lookup_insert_of_ne _ ne]
  have full : Copy.Source z.heap (.report 5) out := by
    apply reportSource_mono ownSrc
    intro c m
    rw [zh]
    exact Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (inc c m)))
  have rep : CoreRep d i I (table out) owned := by
    refine ⟨⟨A,B,out,a,b,h,chg,sub,vis,rfl,free,rfl,ownSrc⟩,?_,dir.2⟩
    intro p mp k
    obtain ⟨_,l,_⟩ := dir.1 p mp
    exact dz _ (Finmap.mem_keys.mp k) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some l))
  obtain ⟨t,rows,ads,emit,ht,dr,df,keys,nd,_,pkt,pres⟩ := buildReportPacketRoutine_runs
    z owned s.heap 5 (d:=d) zh first full (fun c m => based _ (sub m)) (table_named vis)
  rw [vis] at pkt
  have bound : out.length ≤ I.left.length + I.right.length := by
    have card := List.toFinset_card_of_nodup (Tie.Book.nodup I)
    have le : I.visible.toFinset ⊆ I.points :=
      fun _ m => Tie.visible_point (List.mem_toFinset.mp m)
    have len : out.length = I.visible.length := by simpa using congrArg List.length vis
    rw [len,← card]
    exact (Finset.card_le_card le).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
  have us : u.size = 2 * (I.left.length + I.right.length) + s.size := by
    rw [Store.size,ua,rows_union_card da,sz]; rfl
  have vs : v.size = u.size := by
    rw [Store.size,vb,rows_union_card db,chg.1,sz,us]; rfl
  have zs : z.size = 2 * (I.left.length + I.right.length) + 1 + s.size := by
    rw [Store.size,zh,rows_union_card dz,rep.live_space]; rfl
  refine ⟨t,owned,rows,i,table out,ads,(Routine.seq_runs 8 load (Routine.seq_runs 8 scan
    (Routine.seq_runs 8 pub emit))).mono (by omega) ?_,ht,dz,df,dr,keys,nd,
    (pres 9 (by decide)).trans root,rep,pkt⟩
  change _ ≤ s.size + _
  omega

end DCH.Unified.Merger.CertRefine
