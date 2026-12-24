module

public import DCH.JoinDelete.JoinFork
import Mathlib.Tactic

/-! The two physical merger creations in Join. The ordinary fork is the
left child of the proper fork. Its right child is a newly allocated empty
extractor leaf. Both native merger states and both horizontal levels remain
resident on return. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.JoinFork
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open SharedHandle.Alignment (Item locate addresses)
open scoped Classical

def saveChild : Code := assign (.copy 13 12)
def startLeaf : Code := ops [.assignment (.copy 13 15),.assignment (.constant 0 5),.write 13 2 5]
def leafProgram : Routine 16 9 := .seq 0 (saveChild.code 0) (.seq 0 JoinLevel.alloc (startLeaf.code 0))
def emptyRow := Function.update JoinLevel.blank 2 (.scalar 0)

structure EmptyLeaf (h : Storage) (node : ℕ) : Prop where
  header : h.lookup node=some emptyRow

theorem EmptyLeaf.thread {h node} (s : EmptyLeaf h node) : Thread h node [] :=
  ⟨⟨by simp [FingerTree.Code.read,s.header,emptyRow,JoinLevel.blank,nextAt,Function.update],trivial⟩,
    ⟨by simp [FingerTree.Code.read,s.header,emptyRow,JoinLevel.blank,nextAt,Function.update],trivial⟩,by simp,trivial⟩

theorem EmptyLeaf.count {h node} (s : EmptyLeaf h node) : FingerTree.Code.read h node 2=some (.scalar 0) := by
  simp [FingerTree.Code.read,s.header,emptyRow]

theorem leaf_runs (m : Mem) (child : ℕ) (arg : m.reg 13=.ptr child) :
    ∃ n leaf,leafProgram.Runs m n 10 (m.size+1) ∧ EmptyLeaf n.heap leaf ∧ Extends m.heap n.heap ∧
      n.heap.keys=insert leaf m.heap.keys ∧ leaf∉m.heap.keys ∧ n.reg 12=.ptr child ∧ n.reg 15=.ptr leaf := by
  let u := m.put 12 (.ptr child)
  have move : saveChild.exec m=some u := by simp [saveChild,assign,Script.exec,Atom.exec,Assignment.eval,arg,u]
  let leaf := JoinLevel.rootOf u.heap
  let w := JoinLevel.allocated u
  let n : Mem := ⟨((w.put 15 (.ptr leaf)).put 5 (.scalar 0)).reg,m.heap.insert leaf emptyRow⟩
  have put : startLeaf.exec w=some n := by
    simp [startLeaf,ops,Script.exec,Atom.exec,Assignment.eval,n,w,u,leaf,JoinLevel.allocated,emptyRow,
      Store.put,Function.update,Finmap.insert_insert]
  have fresh : leaf∉m.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have size : w.size=m.size+1 := by change (m.heap.insert leaf JoinLevel.blank).keys.card=m.heap.keys.card+1;rw [insertKeys,Finset.card_insert_of_notMem fresh]
  exact ⟨n,leaf,(Routine.seq_runs 0 (saveChild.sound 0 move).1 (Routine.seq_runs 0 (JoinLevel.alloc_runs u) (startLeaf.sound 0 put).1)).mono
    (by decide) (by change max m.size (max (m.size+1) w.size)≤m.size+1;omega),⟨Finmap.lookup_insert ..⟩,
    fun i row lk => (Finmap.lookup_insert_of_ne _ (fun (eq : i=leaf) => fresh (eq ▸ Finmap.mem_of_lookup_eq_some lk))).trans lk,
    insertKeys ..,fresh,rfl,rfl⟩

def twoLevels : Routine 16 9 := .seq 0 program (.seq 0 leafProgram program)

structure Joined (h k : Storage) (d : Directory) (S T : Finset Point) (left right child leaf root : ℕ) where
  childDir : ℕ
  topDir : ℕ
  lower : List Cell
  upper : List Cell
  lowerRoot : JoinLevel.Root k child childDir left right lower
  upperRoot : JoinLevel.Root k root topDir child leaf upper
  extractor : EmptyLeaf k leaf
  lowerHull : JoinVisibility.HullList d k (S∪T) lower
  upperHull : JoinVisibility.HullList d k (S∪T) upper
  lowerCache : Cache h k (inputsAt false S T) childDir lower
  upperCache : Cache h k (inputsAt false (S∪T) ∅) topDir upper
  ownsNodes : [root,child,leaf].Nodup ∧ ∀ i∈[root,child,leaf],i∉h.keys
  disjointLevels : (lower.map Cell.addr).Disjoint (upper.map Cell.addr)
  headerApart : [root,child,leaf].Disjoint ((lower++upper).map Cell.addr)
  cacheApart : (lowerCache.rows++upperCache.rows).Disjoint ((lower++upper).map Cell.addr)
  cacheSeparate : lowerCache.rows.Disjoint upperCache.rows
  lowerOrigins : Origins d lowerCache
  upperOrigins : Origins d upperCache

theorem hull_extend {h k d S xs} (ok : JoinVisibility.HullList d h S xs) (ext : Extends h k) :
    JoinVisibility.HullList d k S xs := ⟨ext.chain ok.chain,ok.points,ok.handles⟩

theorem root_extend {h k node dir left right xs} (ok : JoinLevel.Root h node dir left right xs) (ext : Extends h k) :
    JoinLevel.Root k node dir left right xs := ⟨ext _ _ ok.data,ok.level.extend ext⟩

def Cache.extend {h k z I dir out} (c : Cache h k I dir out) (ext : Extends k z) : Cache h z I dir out :=
  {c with after_ := fun i row lk => ext _ _ (c.after_ i row lk),locators := fun q hq => SourceSplice.Extends.read ext (c.locators q hq)}

def Cache.restrict {h k z I dir out} (c : Cache k z I dir out) (ext : Extends h k) : Cache h z I dir out :=
  {c with
    before := fun i row lk => c.before _ _ (ext i row lk)
    shells := fun i hi old => by
      obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp old))
      exact c.shells i hi (Finmap.mem_of_lookup_eq_some (ext _ _ lk))
    private_ := fun i hi old => by
      obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp old))
      exact c.private_ i hi (Finmap.mem_of_lookup_eq_some (ext _ _ lk))}

theorem two_levels_runs (m : Mem) (d : Directory) (S T : Finset Point) (L R : List Cell) (left right : ℕ)
    (lhs : Thread m.heap left L) (rhs : Thread m.heap right R)
    (a : JoinVisibility.HullList d m.heap S L) (b : JoinVisibility.HullList d m.heap T R)
    (leftReg : m.reg 12=.ptr left) (rightReg : m.reg 15=.ptr right) :
    let len := L.length+R.length+(UpperChain (S∪T)).length
    ∃ n child leaf root,twoLevels.Runs m n (134*len+336) (m.size+3*len+9) ∧
      Nonempty (Joined m.heap n.heap d S T left right child leaf root) ∧ Extends m.heap n.heap ∧
      n.reg 13=.ptr root ∧ n.reg 12=.ptr child ∧ n.reg 15=.ptr leaf := by
  dsimp only
  obtain ⟨k,child,cdir,xs,lower,low,hull,⟨cache,bases⟩,old,newChild,atChild,_,_,_,_⟩ :=
    program_runs m d S T L R left right lhs rhs a b leftReg rightReg
  obtain ⟨w,leaf,empty,unused,prev,_,newLeaf,childArg,leafArg⟩ := leaf_runs k child atChild
  have emptyChain : UpperChain ∅=[] := List.eq_nil_iff_forall_not_mem.mpr (fun p hp => Finset.notMem_empty p (upperVertices_subset _ (mem_upperChain.mp hp)))
  have noHull : JoinVisibility.HullList d w.heap ∅ [] := ⟨trivial,emptyChain.symm,by simp⟩
  obtain ⟨n,root,dir,ys,upper,top,hull₂,⟨cache₂,bases₂⟩,ext,newRoot,rootArg,_,_,childEnd,leafEnd⟩ := program_runs w d (S∪T) ∅ xs [] child leaf
    (low.level.extend prev) unused.thread (hull_extend hull prev) noHull childArg leafArg
  have wExt : Extends m.heap w.heap := fun i row lk => prev _ _ (old i row lk)
  have kExt : Extends k.heap n.heap := fun i row lk => ext _ _ (prev i row lk)
  have length := congrArg List.length hull.points
  simp only [List.length_map] at length
  have childLive := Finmap.mem_of_lookup_eq_some low.data
  have childW := Finmap.mem_of_lookup_eq_some (prev _ _ low.data)
  have leafW := Finmap.mem_of_lookup_eq_some unused.header
  have absent {h k : Storage} {i} (extension : Extends h k) (free : i∉k.keys) : i∉h.keys := by
    intro hi
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
    exact free (Finmap.mem_of_lookup_eq_some (extension _ _ lk))
  have nodes : [root,child,leaf].Nodup := by
    simp [show root≠child from fun eq => newRoot (eq ▸ childW),show root≠leaf from fun eq => newRoot (eq ▸ leafW),
      show child≠leaf from fun eq => newLeaf (eq ▸ childLive)]
  refine ⟨n,child,leaf,root,(Routine.seq_runs 0 lower (Routine.seq_runs 0 empty upper)).mono ?_ ?_,
    ⟨⟨cdir,dir,xs,ys,root_extend low kExt,top,⟨ext _ _ unused.header⟩,hull_extend hull kExt,by simpa using hull₂,
      cache.extend kExt,cache₂.restrict wExt,⟨nodes,by simp [absent wExt newRoot,newChild,absent old newLeaf]⟩,?apart,?headers,?hidden,?separate,
      ⟨bases.points,bases.hidden⟩,⟨bases₂.points,bases₂.hidden⟩⟩⟩,
    fun i row lk => ext _ _ (wExt i row lk),rootArg,childEnd,leafEnd⟩
  · simp;omega
  · have ks := lower.output_size
    have ws := empty.output_size
    simp;omega
  case apart =>
    intro i hi htop
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (hull.chain.live _ hi)))
    exact cache₂.output i htop (Finmap.mem_of_lookup_eq_some (cache₂.before _ _ (prev _ _ lk)))
  case headers =>
    intro i mem touched
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rw [List.map_append,List.mem_append] at touched
    rcases touched with lowSlot|topSlot
    · have inK := hull.chain.live i lowSlot
      rcases mem with rfl|rfl|rfl
      · exact newRoot (extends_mem prev inK)
      · exact (List.nodup_cons.mp low.level.unique).1 lowSlot
      · exact newLeaf inK
    · rcases mem with rfl|rfl|rfl
      · exact (List.nodup_cons.mp top.level.unique).1 topSlot
      · exact cache₂.output_fresh topSlot childW
      · exact cache₂.output_fresh topSlot leafW
  case hidden =>
    intro i mem touched
    change i∈cache.rows++cache₂.rows at mem
    rw [List.map_append,List.mem_append] at touched
    rcases List.mem_append.mp mem with lowerRow|upperRow <;> rcases touched with lowerSlot|upperSlot
    · exact cache.output i lowerSlot (cache.rows_live lowerRow)
    · exact cache₂.output_fresh upperSlot (extends_mem prev (extends_mem cache.after_ (cache.rows_live lowerRow)))
    · exact cache₂.rows_fresh upperRow (extends_mem prev (hull.chain.live i lowerSlot))
    · exact cache₂.output i upperSlot (cache₂.rows_live upperRow)
  case separate =>
    intro i lowerRow upperRow
    exact cache₂.rows_fresh upperRow (extends_mem prev (extends_mem cache.after_ (cache.rows_live lowerRow)))

end DCH.JoinDelete.Physical.JoinFork
