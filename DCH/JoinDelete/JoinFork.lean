module

public import DCH.JoinDelete.JoinLevel
import Mathlib.Tactic

/-! Native creation of a forest fork from the two child headers. Either or
both input levels may be empty. The returned header names the resident
merger directory and the permanent forward and backward hull threads. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.JoinFork
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open SharedHandle.Alignment (Item locate addresses)
open scoped Classical

def arguments : Code := ops [.assignment (.copy 15 13),.assignment (.copy 12 9),.assignment (.clear 1)]
def create := ExtractorSources.createWith arguments
def program : Routine 16 9 := .seq 0 create JoinLevel.program

/-- Physical creation supplies both the merger call receipt and a retained
heap into which all the old rows still embed. The output occurrences and
the private merger records can thus be identified independently. -/
structure Cache (h k : Storage) (I : Inputs) (dir : ℕ) (out : List Cell) where
  retained : Memory
  l : ℕ
  r : ℕ
  a : List Cell
  b : List Cell
  entries : List Item
  before : Extends h retained.heap
  after_ : Extends retained.heap k
  ready : SharedHandle.Creation.Ready retained I dir l r a b entries
  call : MergerOutput.Created retained I (locate entries) a b
  shells : ∀ i∈addresses a b,i∉h.keys
  private_ : ∀ i∈[dir,l,r]++entries.map Item.addr,i∉h.keys
  output : ∀ i∈out.map Cell.addr,i∉retained.heap.keys
  locators : LocatorPublication.Published k (locate entries) out

def Cache.rows {h k I dir out} (c : Cache h k I dir out) := [dir,c.l,c.r]++addresses c.a c.b++c.entries.map Item.addr

theorem Cache.rows_fresh {h k I dir out} (c : Cache h k I dir out) {i} (hi : i∈c.rows) : i∉h.keys := by
  simp only [Cache.rows,List.mem_append] at hi
  rcases hi with (hdr|src)|handles
  · exact c.private_ _ (List.mem_append_left _ hdr)
  · exact c.shells _ src
  · exact c.private_ _ (List.mem_append_right _ handles)

theorem Cache.rows_live {h k I dir out} (c : Cache h k I dir out) {i} (hi : i∈c.rows) : i∈c.retained.heap.keys := by
  simp only [Cache.rows,List.mem_append] at hi
  rcases hi with (hdr|src)|handles
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact Finmap.mem_of_lookup_eq_some (fetch c.ready.roots.leftHeader).choose_spec.1
    · exact Finmap.mem_of_lookup_eq_some (fetch c.ready.roots.leftSource.forward.1).choose_spec.1
    · exact Finmap.mem_of_lookup_eq_some (fetch c.ready.roots.rightSource.forward.1).choose_spec.1
  · simp only [addresses,List.map_append,List.mem_append] at src
    exact src.elim (c.ready.roots.leftSource.cells.live i) (c.ready.roots.rightSource.cells.live i)
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
    exact Finmap.mem_of_lookup_eq_some (fetch (c.ready.refs e he).2.2.1).choose_spec.1

theorem extends_mem {h k : Storage} (ext : Extends h k) {i} (hi : i∈h.keys) : i∈k.keys := by
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
  exact Finmap.mem_of_lookup_eq_some (ext _ _ lk)

theorem Cache.output_fresh {h k I dir out} (c : Cache h k I dir out) {i} (hi : i∈out.map Cell.addr) :
    i∉h.keys := fun hit => c.output i hi (extends_mem c.before hit)

/-- Copied source cells retain their caller bases. Hidden handles start
without incoming bridges, so later initialization visits only the public chain. -/
structure Origins {h k I dir out} (d : Directory) (c : Cache h k I dir out) : Prop where
  points : ∀v∈c.a++c.b,v.base=d.base v.point
  hidden : ∀q∈I.points,q∉I.visible →
    FingerTree.Code.read c.retained.heap (locate c.entries q) 5=some .nil

theorem program_runs (m : Mem) (d : Directory) (S T : Finset Point) (L R : List Cell) (left right : ℕ)
    (lhs : Thread m.heap left L) (rhs : Thread m.heap right R)
    (a : JoinVisibility.HullList d m.heap S L) (b : JoinVisibility.HullList d m.heap T R)
    (leftReg : m.reg 12=.ptr left) (rightReg : m.reg 15=.ptr right) :
    ∃ n node dir out,program.Runs m n (134*(L.length+R.length)+162) (m.size+3*(L.length+R.length)+4) ∧
      JoinLevel.Root n.heap node dir left right out ∧ JoinVisibility.HullList d n.heap (S∪T) out ∧
      (∃c : Cache m.heap n.heap (inputsAt false S T) dir out,Origins d c) ∧ Extends m.heap n.heap ∧ node∉m.heap.keys ∧
      n.reg 13=.ptr node ∧ n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ n.reg 12=.ptr left ∧ n.reg 15=.ptr right := by
  have init : arguments.exec m=some (((m.put 13 (.ptr right)).put 9 (.ptr left)).put 1 .nil) := by
    simp [arguments,ops,Script.exec,Atom.exec,Assignment.eval,leftReg,rightReg,Store.put,Function.update]
  obtain ⟨k,ret,A,B,out,dir,l,r,es,made,old,ext,ready,res,hull,loc,fresh,_,shells,rows,call,_,left_,right_,cache,bases,hidden⟩ :=
    ExtractorSources.create_pair arguments m d L R lhs rhs a b leftReg (by decide) init
  obtain ⟨n,node,level,root,free,_,same,fields,node_,first,finalDir,leftEnd,rightEnd⟩ :=
    JoinLevel.program_runs k out dir left right hull.chain res cache left_ (right_.trans rightReg)
  have outer : Extends ret.heap n.heap := by
    intro i row lk
    have live := Finmap.mem_of_lookup_eq_some lk
    have ne : i≠node := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some (ext i row lk))
    exact (same i ne (fun hi => fresh i hi live)).trans (ext i row lk)
  have old_ : Extends m.heap n.heap := fun i row lk => outer i row (old i row lk)
  have published : LocatorPublication.Published n.heap (locate es) out := by
    intro c hc
    have ne : c.addr≠node := fun eq => free (eq ▸ hull.chain.live _ (List.mem_map_of_mem hc))
    exact (fields _ _ ne (by decide)).trans (loc c hc)
  have count := SharedHandle.Creation.visible_length (inputsAt false S T)
  rw [inputsAt_visible] at count
  have outLen := congrArg List.length hull.points
  have leftLen := congrArg List.length a.points
  have rightLen := congrArg List.length b.points
  simp only [List.length_map] at outLen leftLen rightLen
  change (UpperChain (S∪T)).length≤(UpperChain S).length+(UpperChain T).length at count
  exact ⟨n,node,dir,out,(Routine.seq_runs 0 made level).mono (by omega) (by have sz := made.output_size;omega),
    root,⟨root.level.cells,hull.points,hull.handles⟩,
    ⟨⟨ret,l,r,A,B,es,old,outer,ready,call,shells,rows,fresh,published⟩,bases,hidden⟩,old_,fun exists_ => by
      obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp exists_))
      exact free (Finmap.mem_of_lookup_eq_some (ext _ _ (old _ _ lk))),node_,first,finalDir,leftEnd,rightEnd⟩

end DCH.JoinDelete.Physical.JoinFork
