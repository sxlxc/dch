module

public import DCH.Unified.Merger.CertRefine.Scan
public import DCH.Merger.TiePublic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical PerturbCmp
open DCH.JoinDelete.Physical (Directory)
open DCH.Unified.JoinDelete ScanSafety
open FingerTree24Mut (Step)
open scoped Classical

variable {d : Directory} {tag : Tag} {ps : List Point} {xs : List Cell} {a : Rows 10}

theorem ChainRep.mem (h : ChainRep d tag ps xs a) {c : Cell} (m : c ∈ xs) :
    c.addr ∈ a.keys := by
  obtain ⟨_,_,l,_⟩ := h.rows c m
  exact Finmap.mem_of_lookup_eq_some l

theorem ChainRep.source (h : ChainRep d tag ps xs a) {b : Rows 10}
    (inc : ∀ i ∈ a.keys, b.lookup i = a.lookup i) : Copy.Source b (.report 1) xs :=
  reportSource_mono h.links (fun _ m => inc _ (h.mem m))

private theorem link_ref {c : Cell} (m : c ∈ xs) (h : Copy.Source a (.report 1) xs)
    {r : Row} (l : a.lookup c.addr = some r) : Ref (xs.map Cell.addr).toFinset (r 1) := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    obtain ⟨⟨q,lk,_,n⟩,_,tail⟩ := h
    intro i ptr
    rw [List.mem_toFinset,List.map_cons]
    rcases List.mem_cons.mp m with rfl | mx
    · obtain rfl := Option.some.inj (l.symm.trans lk)
      exact .tail _ (head_mem (n.symm.trans ptr))
    exact .tail _ (List.mem_toFinset.mp (ih mx tail _ ptr))

theorem ChainRep.fields (h : ChainRep d tag ps xs a) {i : ℕ} {r : Row}
    (l : a.lookup i = some r) :
    (∀ f : Fin 10, f = 1 ∨ f = 5 ∨ f = 6 → Ref a.keys (r f)) ∧
    ∀ f : Fin 10, ∀ j, r f = .ptr j → j ∈ a.keys ∨ ∃ p ∈ ps, j = d.base p := by
  obtain ⟨c,m,hc⟩ := h.cover _ (Finmap.mem_of_lookup_eq_some l)
  obtain ⟨k,w,rd,cache⟩ := h.rows _ m
  rcases hc with rfl | ⟨v,eq⟩
  · have next : Ref a.keys (r 1) := by
      intro j ptr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (link_ref m h.links l j ptr))
      exact h.mem hx
    obtain rfl := Option.some.inj (l.symm.trans rd)
    constructor
    · rintro f (rfl | rfl | rfl)
      · exact next
      all_goals simp [locatorRow,Ref]
    intro f j ptr
    by_cases e : f = 1
    · exact .inl (next _ (e ▸ ptr))
    fin_cases f <;> simp [locatorRow] at ptr
    · subst j
      exact .inr ⟨c.point,h.points ▸ List.mem_map_of_mem m,h.based c m⟩
    · exact (e rfl).elim
    · subst j; exact .inl (Finmap.mem_of_lookup_eq_some cache)
  · have he := congrFun (Option.some.inj (eq.symm.trans rd)) 2
    simp [locatorRow] at he
    subst i
    obtain rfl := Option.some.inj (l.symm.trans cache)
    constructor
    · rintro f (rfl | rfl | rfl) <;> simp [pointRow,Ref]
    intro f j ptr; fin_cases f <;> simp [pointRow] at ptr

structure Loaded (d : Directory) (I : Inputs) (A B : List Cell) (a : Rows 10) : Prop where
  parts : ∃ l r, a = r ∪ l ∧ r.Disjoint l ∧
    ChainRep d .left I.left A l ∧ ChainRep d .right I.right B r

variable {I : Inputs} {A B : List Cell}

theorem Loaded.info (h : Loaded d I A B a) :
    A.map Cell.point = I.left ∧ B.map Cell.point = I.right ∧
    a.keys.card = 2 * (I.left.length + I.right.length) ∧
    MergeMachine.Unique (A ++ B) ∧ Based d (A ++ B) ∧
    ∀ c ∈ A ++ B, c.addr ∈ a.keys ∧ c.point ∈ I.points := by
  obtain ⟨l,r,rfl,dis,x,y⟩ := h.parts
  refine ⟨x.points,y.points,by rw [rows_union_card dis,x.size,y.size]; omega,?_,?_,?_⟩
  · rw [MergeMachine.Unique,List.map_append,List.nodup_append]
    refine ⟨x.unique,y.unique,?_⟩
    intro i ha j hb eq; subst j
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,n,e⟩ := List.mem_map.mp hb
    exact dis _ (Finmap.mem_keys.mp (e ▸ y.mem n)) (Finmap.mem_keys.mp (x.mem m))
  · intro c m; exact (List.mem_append.mp m).elim (x.based c) (y.based c)
  · intro c m
    rw [Finmap.keys_union,Inputs.points,← x.points,← y.points]
    rcases List.mem_append.mp m with m | m
    · exact ⟨Finset.mem_union_right _ (x.mem m),
        Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem m))⟩
    exact ⟨Finset.mem_union_left _ (y.mem m),
      Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem m))⟩

theorem Loaded.fields (h : Loaded d I A B a) {i : ℕ} {r : Row} (l : a.lookup i = some r) :
    (∀ f : Fin 10, f = 1 ∨ f = 5 ∨ f = 6 → Ref a.keys (r f)) ∧
    ∀ f : Fin 10, ∀ j, r f = .ptr j → j ∈ a.keys ∨ ∃ p ∈ I.points, j = d.base p := by
  obtain ⟨u,v,rfl,_,x,y⟩ := h.parts
  rw [Finmap.keys_union]
  by_cases m : i ∈ v
  · rw [Finmap.lookup_union_left m] at l
    obtain ⟨one,two⟩ := y.fields l
    refine ⟨fun f hf j p => Finset.mem_union_left _ (one f hf j p),?_⟩
    intro f j p
    rcases two f j p with mem | ⟨q,hq,e⟩
    · exact .inl (Finset.mem_union_left _ mem)
    exact .inr ⟨q,Tie.side_in (I:=I) (d:=true) hq,e⟩
  rw [Finmap.lookup_union_right m] at l
  obtain ⟨one,two⟩ := x.fields l
  refine ⟨fun f hf j p => Finset.mem_union_right _ (one f hf j p),?_⟩
  intro f j p
  rcases two f j p with mem | ⟨q,hq,e⟩
  · exact .inl (Finset.mem_union_right _ mem)
  exact .inr ⟨q,Tie.side_in (I:=I) (d:=false) hq,e⟩

theorem under {frame : Rows 10} (dis : a.Disjoint frame)
    {i : ℕ} {r : Row} (l : frame.lookup i = some r) : (a ∪ frame).lookup i = some r :=
  (Finmap.lookup_union_right (fun m => dis _ m
    (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some l)))).trans l

theorem extendDir {frame : Rows 10} {U : Finset Point} (dis : a.Disjoint frame)
    (dir : DirStored10 d frame U) : DirStored10 d (a ∪ frame) U := by
  refine ⟨?_,dir.2⟩
  intro p m
  obtain ⟨r,l,b,c⟩ := dir.1 p m
  exact ⟨r,under dis l,b,c⟩

theorem extendPacket {frame : Rows 10} {w : Word} {ads : List ℕ} (dis : a.Disjoint frame)
    (pkt : Packet10 d frame w ps ads) : Packet10 d (a ∪ frame) w ps ads := by
  induction ps generalizing w ads with
  | nil => cases ads <;> exact pkt
  | cons p ps ih =>
    cases ads with
    | nil => exact pkt
    | cons i rest =>
      obtain ⟨hw,r,l,b,tl⟩ := pkt
      exact ⟨hw,r,under dis l,b,ih tl⟩

def switchSide : Step 16 10 := .seq (.copy 0 11) (.copy 10 0)
def setupScan : Step 16 10 := .seqList [.copy 0 1,.copy 0 10,.copy 11 0,.clear 2,.clear 3]

def loadRoutine : Program := .seq 8 (rCopy 1 10) <|
  .seq 8 (allocChainFromPacketRoutine .left) <|
  .seq 8 (switchSide.toRoutine 8) <|
  .seq 8 (allocChainFromPacketRoutine .right) (setupScan.toRoutine 8)

theorem loadRoutine_runs (s : Mem) {aa bb : List ℕ}
    (dir : DirStored10 d s.heap I.points) (left : Packet10 d s.heap (s.reg 0) I.left aa)
    (right : Packet10 d s.heap (s.reg 1) I.right bb) :
    ∃ t a A B, loadRoutine.Runs s t (38 * (I.left.length+I.right.length)+41)
        (s.size + 2*(I.left.length+I.right.length)) ∧
      t.heap = a ∪ s.heap ∧ a.Disjoint s.heap ∧ Loaded d I A B a ∧
      t.reg 0 = head A ∧ t.reg 1 = head B ∧ t.reg 2 = .nil ∧ t.reg 3 = .nil ∧
      t.reg 11 = head A ∧ t.reg 10 = head B := by
  let u := s.put 10 (s.reg 1)
  have cp := rCopy_runs s 1 10
  obtain ⟨v,l,A,go,hl,dl,top,x,keep⟩ := allocChainFromPacketRoutine_runs u .left dir
    (fun _ m => Tie.side_in (I:=I) (d:=false) m) (ps:=I.left) (as_:=aa)
    (by simpa [u,Store.put] using left)
  let z := (v.put 11 (v.reg 0)).put 0 (v.reg 10)
  have sw : (switchSide.toRoutine 8).Runs v z 3 v.size :=
    (Step.sound _ _ (by simp [switchSide,Step.exec,z,Store.put])).1
  have hz : z.heap = l ∪ s.heap := hl
  have rz : z.reg 0 = s.reg 1 := by simp [z,Store.put,keep 10 (by decide),u]
  obtain ⟨w,r,B,go',hr,dr,top',y,save⟩ := allocChainFromPacketRoutine_runs z .right
    (d:=d) (U:=I.points) (by rw [hz]; exact extendDir dl dir)
    (fun _ m => Tie.side_in (I:=I) (d:=true) m) (ps:=I.right) (as_:=bb)
    (by rw [hz,rz]; exact extendPacket dl right)
  let t := ((((w.put 1 (w.reg 0)).put 10 (w.reg 0)).put 0 (w.reg 11)).put 2 .nil).put 3 .nil
  have prep : (setupScan.toRoutine 8).Runs w t 9 w.size :=
    (Step.sound _ _ (by simp [setupScan,Step.seqList,Step.exec,t,Store.put])).1
  have leftTop : w.reg 11 = head A := by rw [save 11 (by decide)]; simp [z,Store.put,top]
  have sv : v.size = s.size + 2 * I.left.length := by
    rw [Store.size,hl,rows_union_card dl,x.size,Nat.add_comm]; rfl
  have su : u.size = s.size := rfl
  have sz : z.size = v.size := rfl
  have sw' : w.size = z.size + 2 * I.right.length := by
    rw [Store.size,hr,rows_union_card dr,y.size,Nat.add_comm]; rfl
  have sep := rows_disjoint_union_right.mp (hz ▸ dr : r.Disjoint (l ∪ s.heap))
  refine ⟨t,r ∪ l,A,B,(Routine.seq_runs 8 cp (Routine.seq_runs 8 go (Routine.seq_runs 8 sw
    (Routine.seq_runs 8 go' prep)))).mono (by omega) (by omega),?_,rows_disjoint_union_left.mpr ⟨sep.2,dl⟩,
    ⟨l,r,rfl,sep.1,x,y⟩,?_⟩
  · change w.heap = _; rw [hr,hz,rows_union_assoc]
  · simp [t,Store.put,top',leftTop]

end DCH.Unified.Merger.CertRefine
