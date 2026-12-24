module
public import DCH.Unified.Merger.TieBookWrapper.Patch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

variable {M : DisjointPaddedMerger} {d : Directory} {dir k : ℕ} {I : Inputs} {loc : LocatorTable}
  {s : State M} {h f : Heap} {p : Point} {side : Bool} {L : List Point} {ids : List ℕ}
local notation "J" => I.replace side p L
local notation "peak_" => rate M * (volume I + L.length) + f.keys.card

def editCode (M : DisjointPaddedMerger) (side : Bool) : Machine M :=
  seq (embed M ((enter side).toRoutine 8)) (seq (prepare M side) (patch M side))

def replace (M : DisjointPaddedMerger) (side : Bool) : Machine M :=
  seq (embed M ((probe 0 1).toRoutine 8))
    (ifEq (bank M 6) (bank M 8) (editCode M side) (embed M (rClear 0)))

theorem edit_runs (rep : Rep M d dir I loc k h) (edit : LegalReplace I side p L) (gone : p ∉ L)
    (x : Split (view s).heap h f) (ds : DirStored10 d f (I.points ∪ L.toFinset))
    (top : (view s).reg 9 = .ptr dir) (cur : (view s).reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d f ((view s).reg 1) L ids) (nd : ids.Nodup) :
    ∃ t m k' work, (editCode M side).Runs s t work peak_ ∧
      Output M d dir (J) k' (view t) f m (I.report J) ∧
      (∀ q ∈ I.visible, q ∈ (J).visible → m q = loc.locate q) ∧
      13+work+k' ≤ k+rate M*(1+L.length+(I.report J).length) := by
  have legal := rep.legal
  have bound := rep.live
  obtain ⟨r,H,u,c,b,w,flags,core,bk,cb,n,rfl⟩ := rep.parts
  have sz : s.size ≤ peak_ := by
    rw [← sizeView,Store.size,x.size]
    exact Nat.add_le_add (bound.trans (Nat.mul_le_mul_left _ (by omega))) le_rfl
  obtain ⟨sp,nf⟩ := unmount x n
  obtain ⟨cf,bf⟩ := rows_disjoint_union_left.mp sp.sep
  have start : Split (view s).heap c (b ∪ tailHeap f dir r w) :=
    ⟨by rw [sp.eq,Finmap.union_assoc],rows_disjoint_union_right.mpr ⟨cb,cf⟩⟩
  obtain ⟨y,go,a,want,own⟩ := enter_runs core bk edit.exposed start bf nf top cur side
  obtain ⟨z,one,e⟩ := embed_runs go
  rw [← e] at a want own
  obtain ⟨j,k1,cost,two,ready,fee⟩ := prepare_runs a legal flags edit.exposed edit.present
    (growDir ds Finset.subset_union_left (fun _ _ => id)) want own
  obtain ⟨t,m,k',w',three,out,keep,pay⟩ := patch_runs legal flags edit gone ds ready pkt nd
  have room : (M.C+1)*volume I+f.keys.card ≤ peak_ := Nat.add_le_add
    (Nat.mul_le_mul (by unfold rate;omega) (by omega)) le_rfl
  refine ⟨t,m,k',_,(Routine.seq_runs (bank M 8) one
    (Routine.seq_runs (bank M 8) two three)).mono le_rfl (by rw [sizeView];omega),out,keep,?_⟩
  have le : M.C ≤ M.C*(1+L.length+(I.report J).length) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [rate,Nat.add_mul,Nat.mul_assoc];omega

theorem replace_runs (rep : Rep M d dir I loc k h) (edit : LegalReplace I side p L)
    (x : Split (view s).heap h f) (ds : DirStored10 d f (I.points ∪ L.toFinset))
    (top : (view s).reg 9 = .ptr dir) (cur : (view s).reg 0 = .ptr (loc.locate p))
    (pkt : Packet10 d f ((view s).reg 1) L ids) (nd : ids.Nodup) :
    ∃ t m k' work, (replace M side).Runs s t work peak_ ∧
      Output M d dir (J) k' (view t) f m (I.report J) ∧
      (∀ q ∈ I.visible, q ∈ (J).visible → m q = loc.locate q) ∧
      work+k' ≤ k+rate M*(1+L.length+(I.report J).length) := by
  obtain ⟨v,l,b⟩ := rep.locator p edit.exposed
  obtain ⟨u,go,eq,r0,r1,_,r9,_,nil,test⟩ := probe_runs cur (x.read l) b (packetFront pkt x)
    (fun q mq => ds.2 (Finset.mem_union_left _ (Tie.visible_point edit.exposed))
      (Finset.mem_union_right _ (List.mem_toFinset.mpr mq))) (.inl rfl) (.inr rfl)
  obtain ⟨z,one,e⟩ := embed_runs go
  rw [← e] at eq r0 r1 r9 nil test
  have sz : (view s).size ≤ peak_ := by
    rw [Store.size,x.size]
    exact Nat.add_le_add (rep.live.trans (Nat.mul_le_mul_left _ (by omega))) le_rfl
  by_cases kept : p ∈ L
  · obtain ⟨singleton,fixed⟩ := LegalReplace.singleton_of_mem rep.legal edit kept
    have ne : (view z).reg 6 ≠ (view z).reg 8 := by rw [nil,ne_eq,test];simp [singleton]
    obtain ⟨t,two,ev⟩ := embed_runs (rClear_runs (view z) 0)
    have branch := chooseNo (P:=editCode M side) ne two
    have vz : (view z).size = (view s).size := by rw [Store.size,eq];rfl
    rw [fixed,show I.report I = [] by simp [Inputs.report,List.filter_eq_nil_iff]]
    refine ⟨t,loc.locate,k,_,(Routine.seq_runs (bank M 8) one branch).mono le_rfl (by omega),
      ?_,fun _ _ _ => rfl,by simp [rate,Nat.add_mul];omega⟩
    rw [ev]
    exact ⟨by simp +decide [Store.put,r9,top],h,∅,loc,[],by simpa [Store.put] using eq.trans x.eq,
      x.sep,emptySep _,rows_disjoint_comm (emptySep _),by simp,by simp,rep,rfl,
      show ((view z).put 0 .nil).reg 0 = .nil by simp [Store.put]⟩
  have eq6 := (test.mpr (fun h => kept (List.mem_of_mem_head? h))).trans nil.symm
  obtain ⟨t,m,k',work,run,out,keep,pay⟩ := edit_runs (s:=z) rep edit kept
    ⟨eq.trans x.eq,x.sep⟩ ds (r9.trans top) (r0.trans cur) (r1 ▸ pkt) nd
  exact ⟨t,m,k',_,(Routine.seq_runs (bank M 8) one (chooseYes (Q:=embed M (rClear 0))
    eq6 run)).mono le_rfl (max_le sz le_rfl),out,keep,by omega⟩

end DCH.Unified.Merger.TieBookWrapper
