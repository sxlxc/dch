module
public import DCH.Unified.Merger.SpineFront.Exterior
public import DCH.Unified.Merger.SpineFront.Standard
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath (State)
open Extract
open FingerTree24Mut (Step)

def slabBody : Routine 124 10 :=
  .seq 19 locateAndExtractSlabRoutine ((thread cells).toRoutine 0)

def slabWork := C_locate + 1 + 256

structure PostSlab (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (t : State)
    (owned ext : Heap) (x : Data) (a : Anchors) (lo hi : Loc)
    (rows : List (Bool × SiteData)) (l r : List ℕ) : Prop where
  input : ∃ base g tab, ViewGraph x root base g tab ∧ SpineOverlay x g h
  header : h.lookup root = some (headerRow x)
  logical : Logical x I K u
  near : DisjointCoreFront.Neighbors x b a lo hi
  pivot : a.pivot.addr = u p
  interval : addresses x = l ++ (ids rows ++ r)
  small : 1 ≤ rows.length ∧ rows.length ≤ 24
  known : Seek.Known x b rows
  plain : ∀ z ∈ rows.map Prod.snd, z ∈ x.both ∧ z.owner = none
  reverse : ∀ z, (true,z) ∈ rows → z.inner = []
  clean : NoStale x (ids rows) a.pivot
  saved : Saved t h root l (ids rows) r
  head : t.reg 1 = front (ids rows)
  split : Split t.heap owned (ext ∪ f)
  disjoint : ext.Disjoint f
  detached : ∃ out, Unlinked x root h out l (ids rows) r ∧
    Division x (rows.map Prod.snd) out owned ext
  exterior : Exterior x root h ext l (ids rows) r
  queue : WindowQueue.Rows t.heap (rows.map Prod.snd)
  live : ∀ z ∈ rows.map Prod.snd, CutList.ClosedSite x t.heap z
  domain : (owned ∪ ext).keys = h.keys
  witness : ∀ᶠ τ in levels, Seek.Witness τ I J K G b flip p xs x a lo hi h rows
  decoded : Decoded h lo a.pivot hi
  source : ∃ prior D k, AtGraph D root I K u k prior x

variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {h f : Heap} {b flip : Bool} {p : Point} {xs : List Point} {s : State}

theorem PostSlab.full {x : Data} {a : Anchors} {lo hi : Loc} {rows}
    {owned ext l r} (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
    (standard : Complete root h) :
    ∃ base g tab, LiveGraph x root base g tab ∧ SpineOverlay x g h := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  exact ⟨_,_,_,standard.live live ov post.header,ov⟩

theorem slabBody_runs_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr (u p)) (top : s.reg 31 = .ptr root) :
    ∃ t owned ext a lo hi rows l r, slabBody.Runs s t slabWork s.size ∧
      PostSlab root I J K G u b flip p xs h f t owned ext x a lo hi rows l r := by
  obtain ⟨v,out,base,g,tab,a,lo,hi,rows,l,r,run,part,live,hdr,ov,logic,near,addr,eq,log,
    save,safe,low,high,nd,uniq,kn,rev,all⟩ := liveLocate_at at_ edit sp ptr top
  have plain := plainRows ov kn
  let zs := rows.map Prod.snd
  have perm := partition (zs:=zs) live.graph (fun _ m => (plain _ m).1) uniq
  have simple := (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.1
  rw [(perm.flatMap_right _).nodup_iff,List.flatMap_append] at simple
  have ready : ∀ z ∈ zs, Available out z := by
    intro z m
    have mem := (plain _ m).1
    have cl := (payload live ov log).closed live.graph mem
    exact ⟨descriptor live ov log mem,cl.lo.2.1,cl.hi.2.1⟩
  obtain ⟨t,w,ev,sp',dom,queue,away,_,head,keep⟩ :=
    thread_exec (zs:=zs) (js:=cells) part (by decide)
      (by simpa [Extract.cells,Extract.slots,words,ids,zs] using Extract.recorded save.data)
      ((Cursor.subkeys _).nodup (List.nodup_append.mp simple).2.1) ready
  have go := (Step.sound _ 0 ev).1
  have cost : (thread cells).allocs = 0 ∧ (thread cells).cost ≤ 256 := by decide
  rw [cost.1,Nat.add_zero] at go
  obtain ⟨owned,ext,sep,dis,cut,div⟩ := divide live ov log perm sp' dom queue away
  have read (i) (m : i ∈ zs.flatMap SiteData.ids) : t.heap.lookup i = owned.lookup i := by
    rw [sep.eq,Finmap.lookup_union_left (show i ∈ owned by rw [←Finmap.mem_keys,div.keys];exact List.mem_toFinset.mpr m)]
  refine ⟨t,owned,ext,a,lo,hi,rows,l,r,Seek.chain run (go.mono cost.2 le_rfl),
    ⟨_,_,_,live,ov⟩,hdr,logic,near,addr,eq,⟨low,high⟩,kn,plain,rev,safe,save.keep keep,head,
    sep,dis,⟨out,log,div⟩,exterior_live live.graph ov eq nd perm plain log div,?_,?_,?_,all,at_.plain near addr,
    ⟨_,D,k,at_.canonical.choose_spec.1⟩⟩
  · exact Cursor.moveRows div.queue fun i m => read i ((Cursor.subkeys _).subset m)
  · exact fun z m => RetireQueue.move_closed (div.closed z m)
      fun i n => read i (List.mem_flatMap.mpr ⟨z,m,n⟩)
  rw [←cut.eq,dom,log.keys]

theorem slabBody_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr (u p)) (top : s.reg 31 = .ptr root) :
    ∃ t owned ext x a lo hi rows l r, slabBody.Runs s t slabWork s.size ∧
      PostSlab root I J K G u b flip p xs h f t owned ext x a lo hi rows l r := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,owned,ext,rest⟩ := slabBody_runs_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit sp ptr top
  exact ⟨t,owned,ext,x,rest⟩

end DCH.Unified.Merger.SpineFront
