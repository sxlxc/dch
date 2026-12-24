module
public import DCH.Unified.Merger.DisjointCoreWindow.Disconnect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {x y : Data} {r : ℕ} {h f k : Heap} {a : Anchors} {lo hi : Loc}
  {z : SiteData} {o : OwnerRec} {I : Inputs} {u : Name} {b : Bool}

theorem readable_after (g : Graph y r k) (pos : Located y b a) :
    Readable k a := by
  obtain ⟨j,hj,idx,left,right,west,east⟩ := pos.source
  obtain ⟨_,_,cache,p,q,links,loc⟩ := (g.lanes b).cells j hj
  have lt : j < (path y b).length := by simpa [path_length,DisjointCoreFront.nodes] using hj
  have node : addr y b j = a.pivot.node := by
    simp [addr,MergerReplace.Search.atAddr,DisjointCoreFront.nodes,hj,idx]
  have tag : tags y b j = .ptr a.pivot.addr := by
    simp [tags,MergerReplace.Search.atAddr,hj,idx]
  have live : Index y b (y.jump b) k := (g.lanes b).tagged
  have rd := live.nodeRow j lt
  rw [node] at rd
  rw [idx] at cache links loc
  have hp := pos.hull
  have pq : p = a.preHull ∧ q = a.postHull := by
    dsimp only [Data.hullLinks] at links hp
    split_ifs at links hp <;> exact ⟨links.1.trans hp.1.symm,links.2.trans hp.2.symm⟩
  refine ⟨?_,cache,⟨_,rd,west.symm,east.symm,tag⟩,
    pivot_distinct g (inAll (b:=b) (idx ▸ List.getElem_mem hj))⟩
  rw [Anchors.row,left,right,← pq.1,← pq.2]
  exact loc

structure PreparedWindow (D : Directory) (r : ℕ) (I : Inputs) (K : Finset Point)
    (u : Name) (cost : ℕ) (b : Bool) (p : Point) (pkt : Word) (h f : Heap)
    (x : Data) (a : Anchors) (lo hi : Loc) (s : InitLane.Wide) : Prop where
  frame : Split s.heap h f
  layout : ∃ g tab, LiveGraph x r g h tab ∧ Readable g a ∧ Isolated x g a.pivot
  logic : Logical x I K u
  bases : Bases D I x h
  price : cost = charge I x
  loc : Located x b a
  address : a.pivot.addr = u p
  point : a.pivot.point = real K b p
  base : a.pivot.base = some (D.base p)
  near : DisjointCoreFront.Neighbors x b a lo hi
  regs : PortsReady a pkt (.ptr r) s
  owners : DamageRead x lo a.pivot hi s
  small : (damageOwners x lo a.pivot hi).card ≤ 6

theorem prepareWindow_runs {D : Directory} {s : InitLane.Wide} {K G : Finset Point}
    {p : Point} {xs : List Point} {low : Bool} {J : Inputs} {cost : ℕ}
    (rep : CoreRep D r I K u cost h) (edit : PerturbedEdit I K b p xs J G low)
    (part : Split s.heap h f) (cur : s.reg 0 = .ptr (u p)) (root : s.reg 9 = .ptr r) :
    ∃ t w y a lo hi, disconnectAndRead.Runs s t 96 s.size ∧ w.keys = h.keys ∧
      CoreRep D r I K u cost w ∧
      PreparedWindow D r I K u cost b p (s.reg 1) w f y a lo hi t ∧
      ∃ before tab old, LiveGraph before r old h tab ∧ before.lane = y.lane ∧ before.cuts = y.cuts := by
  obtain ⟨x,k,tab,live,l,base,price⟩ := rep.layout
  have dir : Bases D I x k := ⟨fun q m n => base.outside q m
    (Finmap.mem_keys.mpr (live.placed.old (Finmap.mem_keys.mp n))),base.inj,base.realBase⟩
  obtain ⟨a,pos,rd,addr,pt,basePt,_⟩ := locate_pivot live.graph l dir edit.pivot.1 edit.pivot.2.1
  obtain ⟨lo,hi,n⟩ := locate_neighbors l pos edit pt
  obtain ⟨t,j,w,y,run,sp,keys,graph,logic,same,regs,out⟩ :=
    disconnectAndRead_runs live l part rd (by rw [addr];exact cur) n
  have loc : Located y b a := by rw [same];exact ⟨pos.source,pos.hull⟩
  obtain ⟨i,hi',e,_⟩ := loc.source
  have idx := List.getElem?_eq_some_iff.mpr ⟨hi',e⟩
  have vis := public_mem_hull graph.graph logic (inAll (List.mem_of_getElem? idx)) edit.pivot.1 addr
  have base' : Bases D I y w := by
    rw [same];exact ⟨by rw [keys];exact base.outside,base.inj,base.realBase⟩
  have cost' : cost = charge I y := by rw [same];exact price
  rw [root] at regs
  refine ⟨t,w,y,a,lo,hi,run,keys,⟨y,j,tab,graph,logic,base',cost'⟩,⟨sp,
    ⟨j,tab,graph,readable_after graph.graph loc,
      isolated graph.graph logic idx vis (out.no_incoming logic idx)⟩,
    logic,base',cost',loc,addr,pt,basePt,by rw [same];exact ⟨n.span,n.lo,n.hi,n.left,n.right⟩,
    regs,out,damageOwners_card graph.graph logic ..⟩,x,tab,k,live,?_,?_⟩
  all_goals rw [same]

/-- Clearing owners changes neither splitter potential nor payload length.
The window may be queued in either order. -/
theorem archiveReserve_partition {extLeft extRight windowSites : List SiteData}
    (split : x.both.Perm (extLeft ++ extRight ++ windowSites)) :
    archiveReserve extLeft + archiveReserve extRight +
      archiveReserve (windowSites.map unowned) = x.reserve := by
  have eq : archiveReserve (windowSites.map unowned) = archiveReserve windowSites := by
    rw [archiveReserve,List.map_map];rfl
  have total : archiveReserve x.both = archiveReserve (extLeft ++ extRight ++ windowSites) :=
    (split.map siteReserve).sum_eq
  rw [eq,Data.reserve,← archive_append,← archive_append,← archive_append]
  exact total.symm

end DCH.Unified.Merger.DisjointCoreWindow
