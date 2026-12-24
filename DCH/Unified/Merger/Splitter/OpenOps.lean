module
public import DCH.Unified.Merger.Splitter.OpenDelete
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

/-- A packet owns distinct cons cells above an arbitrary residual heap.
Its addresses may be recycled immediately after reading each cell. -/
inductive Packet (frame : Rows) : List Item → Rows → Prop
  | nil : Packet frame [] frame
  | cons {i : Item} {xs : List Item} {g : Rows} {r : Record}
      (tail : Packet frame xs g) (fresh : i.addr ∉ g)
      (key : r lowField = .scalar i.key) (pay : r payloadField = i.payload)
      (next : r nextField = firstPtr xs)
      (localPtrs : ∀ j k, r j = .ptr k → j = nextField ∨ j = payloadField) :
      Packet frame (i::xs) (g.insert i.addr r)

theorem Packet.card {frame g : Rows} {xs} (a : Packet frame xs g) :
    g.keys.card = frame.keys.card + xs.length := by
  induction a with
  | nil => simp
  | cons _ fresh _ _ _ _ ih =>
    rw [keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m)),ih,List.length_cons];omega

def values (xs : List Item) := xs.map fun i => (i.key,i.payload)

def takeCell : Micro :=
  .seqList [.read 31 lowField 2,.read 31 payloadField 3,.read 31 nextField 4,
    .free 31,.copy 4 31]

def transferCell : Code := Routine.seq 27 (takeCell.toRoutine 27) extendRightRoutine

theorem takeCell_runs {s : Mem} {xs ys : List Item} {p : ℕ} {h f g : Rows}
    {i : Item} {row : Record} (a : OpenTreeRep s xs p h (g.insert i.addr row))
    (cursor : s.reg 31 = .ptr i.addr) (fresh : i.addr ∉ g)
    (key : row lowField = .scalar i.key) (pay : row payloadField = i.payload)
    (next : row nextField = firstPtr ys) (tail : Packet f ys g) :
    ∃ u, (takeCell.toRoutine 27).Runs s u 9 s.size ∧ OpenTreeRep u xs p h g ∧
      u.reg 2 = .scalar i.key ∧ u.reg 3 = i.payload ∧ u.reg 31 = firstPtr ys ∧ u.reg 30 = s.reg 30 ∧
      g.keys.card = f.keys.card + ys.length := by
  have away : i.addr ∉ h := fun m => a.disj _ m (Finmap.mem_insert.mpr (.inl rfl))
  have lk : s.heap.lookup i.addr = some row := by
    rw [a.heap,Finmap.lookup_union_right away,Finmap.lookup_insert]
  have hh : s.heap.erase i.addr = h ∪ g := by
    rw [a.heap]
    apply Finmap.ext_lookup
    intro j
    by_cases eq : j = i.addr
    · subst j
      rw [Finmap.lookup_union_right away,Finmap.lookup_eq_none.mpr fresh]
      simp
    rw [Finmap.lookup_erase_ne eq]
    by_cases m : j ∈ h
    · rw [Finmap.lookup_union_left m,Finmap.lookup_union_left m]
    rw [Finmap.lookup_union_right m,Finmap.lookup_union_right m,Finmap.lookup_insert_of_ne _ eq]
  let z := (((s.put 2 (.scalar i.key)).put 3 i.payload).put 4 (firstPtr ys)).put 31 (firstPtr ys)
  let u : Mem := ⟨z.reg,h ∪ g⟩
  have run : takeCell.exec s = some u := by
    simp +decide [takeCell,Step.seqList,Step.exec,Store.put,cursor,lk,key,pay,next,
      Finmap.mem_of_lookup_eq_some lk,hh,u,z]
  refine ⟨u,(Step.sound _ _ run).1,?_,?_,?_,?_,?_,tail.card⟩
  · refine ⟨?_,rfl,fun j hj m => a.disj j hj (Finmap.mem_insert.mpr (.inr m)),?_,?_,?_,?_,?_⟩ <;>
      simp +decide [u,z,Store.put,a.shape,a.left,a.right,a.count,a.null,a.unit]
  all_goals simp +decide [u,z,Store.put]

theorem transferCell_runs {s : Mem} {xs ys : List Item} {i : Item} {p : ℕ} {h f g : Rows}
    (a : OpenTreeRep s xs p h g) (packet : Packet f (i::ys) g)
    (cursor : s.reg 31 = .ptr i.addr) (ord : ∀ x ∈ xs, x.key < i.key) :
    ∃ t b q h' g' w, transferCell.Runs s t w (f.keys.card+ys.length+2*(xs.length+1)+1) ∧
      OpenTreeRep t (xs ++ [⟨b,i.key,i.payload⟩]) q h' g' ∧
      Packet f ys g' ∧ t.reg 31 = firstPtr ys ∧ t.reg 30 = s.reg 30 ∧
      w + C_pot_ins*q ≤ C_pot_ins*p + extendCost+10 := by
  have sz := a.size_le
  rw [packet.card,List.length_cons] at sz
  cases packet with
  | cons tail fresh key pay next =>
    obtain ⟨u,read,rep,k,v,n,stable,card⟩ := takeCell_runs a cursor fresh key pay next tail
    obtain ⟨t,b,q,h',w,run,rep',keep,cost⟩ := extendRightRoutine_runs rep k v ord
    exact ⟨t,b,q,h',_,9+1+w,(Routine.seq_runs 27 read run).mono le_rfl (by rw [card];omega),
      rep',tail,keep.1.trans n,keep.2.trans stable,by omega⟩

def buildLoop : Code := repeatWhileNeq 31 27 27 transferCell

def buildInit : Micro :=
  .seqList [.clear 0,.clear 24,.clear 25,.const 0 26,.clear 27,.const 1 28]

def ofListRoutine : Code := Routine.seq 27 (buildInit.toRoutine 27) buildLoop

theorem buildLoop_runs {s : Mem} {xs ys : List Item} {p : ℕ} {h f g : Rows}
    (a : OpenTreeRep s xs p h g) (packet : Packet f ys g) (cursor : s.reg 31 = firstPtr ys)
    (ord : ((xs ++ ys).map Item.key).Pairwise (· < ·)) :
    ∃ t zs q h' w, buildLoop.Runs s t w (f.keys.card+2*(xs.length+ys.length)+1) ∧
      OpenTreeRep t zs q h' f ∧ values zs = values (xs ++ ys) ∧
      w + C_pot_ins*q ≤ C_pot_ins*p + (extendCost+12)*ys.length+1 := by
  induction ys generalizing s xs p h g with
  | nil =>
    cases packet
    have sz := a.size_le
    exact ⟨s,xs,p,h,1,(whileNeq_done (body:=transferCell) (g:=27)
      (cursor.trans a.null.symm)).mono le_rfl (by simp;omega),a,by simp,by simp;omega⟩
  | cons i ys ih =>
    have lt : ∀ x ∈ xs, x.key < i.key := by
      rw [List.map_append,List.pairwise_append] at ord
      exact fun x hx => ord.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
    have ptr : s.reg 31 = .ptr i.addr := cursor
    obtain ⟨u,b,q,h',g',w,run,rep,tail,n,_,cost⟩ := transferCell_runs a packet ptr lt
    obtain ⟨t,zs,r,h'',k,loop,final,eq,fee⟩ := ih rep tail n (by simpa using ord)
    have sz := a.size_le
    have us := rep.size_le
    rw [packet.card] at sz
    rw [tail.card] at us
    have ne : s.reg 31 ≠ s.reg 27 := by simp [ptr,a.null]
    refine ⟨t,zs,r,h'',w+2+k,(whileNeq_step ne run loop).mono le_rfl ?_,final,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil] at sz us ⊢
      omega
    · simpa [values] using eq
    · rw [List.length_cons,Nat.mul_succ];omega

theorem ofListRoutine_runs {s : Mem} {ys : List Item} {f : Rows}
    (packet : Packet f ys s.heap) (cursor : s.reg 31 = firstPtr ys)
    (ord : (ys.map Item.key).Pairwise (· < ·)) :
    ∃ t zs q h w, ofListRoutine.Runs s t w (f.keys.card+2*ys.length+1) ∧
      OpenTreeRep t zs q h f ∧ values zs = values ys ∧
      w + C_pot_ins*q ≤ (extendCost+12)*ys.length+13 := by
  let u := (((((s.put 0 .nil).put 24 .nil).put 25 .nil).put 26 (.scalar 0)).put 27 .nil).put 28 (.scalar 1)
  have init : (buildInit.toRoutine 27).Runs s u 11 s.size :=
    (Step.sound _ _ (by simp [buildInit,Step.seqList,Step.exec,u])).1
  have a : OpenTreeRep u [] 0 ∅ s.heap := by
    refine ⟨?_,by simp [u,Store.put],fun _ m _ => Finmap.notMem_empty m,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [u,Store.put,firstPtr,lastPtr,optPtr]
    exact .empty
  obtain ⟨t,zs,q,h,w,run,rep,eq,fee⟩ :=
    buildLoop_runs a packet (by simp +decide [u,Store.put,cursor]) ord
  refine ⟨t,zs,q,h,11+1+w,(Routine.seq_runs 27 init run).mono le_rfl ?_,rep,eq,by omega⟩
  simp only [Store.size,packet.card,List.length_nil]
  omega


/-- Adapter from the live open-block register convention to the level
sweeper. It reads both inputs before releasing the first item. -/
def reclaimOpenRoutine : Code :=
  Routine.seq 27 ((Step.seqList (R:=32) (F:=10) [.copy 0 1,.copy 24 6]).toRoutine 27)
    (reclaimTreeRoutine.bank 22)

theorem reclaimOpenRoutine_runs {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}
    (a : OpenTreeRep s xs p h f) :
    ∃ t, reclaimOpenRoutine.Runs s t (22*h.keys.card+15) s.size ∧ t.heap = f := by
  let u := (s.put 1 (s.reg 0)).put 6 (s.reg 24)
  have cp : ((Step.seqList (R:=32) (F:=10) [.copy 0 1,.copy 24 6]).toRoutine 27).Runs s u 3 s.size :=
    (Step.sound _ _ (by simp +decide [Step.seqList,Step.exec,Store.put,u])).1
  have root : OpenShape (u.reg 1) xs p h := by simp +decide [u,Store.put,a.shape]
  have head : u.reg 6 = firstPtr xs := by simp [u,Store.put,a.left]
  obtain ⟨t,run,out⟩ := reclaimTreeRoutine_runs (u:=u.base (R:=10) (K:=22)) root head a.heap a.disj
  have br := reclaimTreeRoutine.bank_runs (u.extra (R:=10) (K:=22)) run
  rw [Store.extend_base] at br
  exact ⟨_,(Routine.seq_runs 27 cp br).mono (by omega)
    (by change max s.size s.size ≤ s.size;omega),out⟩

/-- Extensional comparison with the public abstract block. Payload words
remain in the physical sequence even when comparing only the ordered keys. -/
theorem OpenTreeRep.publicBounds {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}
    (a : OpenTreeRep s xs p h f) :
    TreeSplitter.minimum a.logical = xs.head?.map Item.key ∧
    TreeSplitter.maximum a.logical = xs.getLast?.map Item.key ∧
    (TreeSplitter.deleteMin a.logical).2.items = xs.tail.map Item.key ∧
    (TreeSplitter.deleteMax a.logical).2.items = xs.dropLast.map Item.key := by
  rw [TreeSplitter.minimum_spec,TreeSplitter.maximum_spec,(TreeSplitter.deleteMin_spec _).2,
    (TreeSplitter.deleteMax_spec _).2,a.items]
  simp

theorem OpenTreeRep.publicExtend {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows}
    (a : OpenTreeRep s xs p h f) (k : ℝ) :
    (∀ lt, (TreeSplitter.extendLeft a.logical k lt).items = k :: xs.map Item.key) ∧
    (∀ gt, (TreeSplitter.extendRight a.logical k gt).items = xs.map Item.key ++ [k]) := by
  constructor
  · intro lt
    change k :: a.logical.items = _
    rw [a.items]
  · intro gt
    change a.logical.items ++ [k] = _
    rw [a.items]


/-- One potential for interleaved insertions and deletions. Scaling a
mutation inequality by the other routine's positive coefficient keeps
the full cost of the hardware trace on the left. -/
def openPotential (p : ℕ) := C_pot_ins * C_pot_del * p

theorem extend_amortized {w p q : ℕ} (fee : w+C_pot_ins*q ≤ C_pot_ins*p+extendCost) :
    w+openPotential q ≤ openPotential p+C_pot_del*extendCost := by
  have pos : 1 ≤ C_pot_del := by unfold C_pot_del K_del;omega
  have le := Nat.mul_le_mul_left C_pot_del fee
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm C_pot_del C_pot_ins] at le
  exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left w pos) _) le

theorem delete_amortized {w p q : ℕ} (fee : w+C_pot_del*q ≤ C_pot_del*p+C_del+16) :
    w+openPotential q ≤ openPotential p+C_pot_ins*(C_del+16) := by
  have pos : 1 ≤ C_pot_ins := by unfold C_pot_ins K_split;omega
  rw [Nat.add_assoc] at fee
  have le := Nat.mul_le_mul_left C_pot_ins fee
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc] at le
  exact le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left w pos) _) le

end DCH.Unified.Merger.Splitter
