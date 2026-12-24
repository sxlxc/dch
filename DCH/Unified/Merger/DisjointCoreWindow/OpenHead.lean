module
public import DCH.Unified.Merger.DisjointCoreWindow.RoutedBuild
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open CutList PacketSite
open DisjointCoreCreate.Payload (Path key)
open Cursor (keys)
open WindowQueue (Rows)

variable {I J : Inputs} {K G : Finset Point} {b : Bool} {p : Point} {xs : List Point}
  {vs : List Loc} {z : SiteData} {zs tail : List SiteData} {s t v : Store R_win 10}
  {h g f : Heap} {x data : Data} {w : Interval} {u u' : Name} {r : ℕ}
  {a : Anchors} {lo hi : Loc}

def openRoutedHead (b : Bool) : Routine R_win 10 :=
  .seq (win 8) (prepareHead b) (openDirectPacketRoutine b)

theorem buildInput_of_routed
    (sp : Split t.heap g f) (route : Routed x v t h g zs)
    (first : side zs b = z :: tail) (closed : ClosedSite x g z) (empty : z.inner = [])
    (edit : PerturbedEdit I K b p xs J G false) (pts : vs.map Loc.point = packet false b xs)
    (path : Path s.heap (s.reg (win 27)) (s.reg (win 26)) vs)
    (hp : s.heap = t.heap) (cur : s.reg (win (head b)) = t.reg (win (head b)))
    (rd : guards (windowBank s) w) :
    ∃ y, (prepareHead b).Runs s y 27 s.size ∧
      BuildInput (windowBank y) z g f (front (tail.map SiteData.addr)) vs w.lane 0 ∧
      Rows g tail ∧ ((z::tail).flatMap keys).Nodup := by
  obtain ⟨y,go,heap,reg,start,stop,rad,slice⟩ := prepareHead_runs rd b
  have rows := route.log.newRows b
  rw [first] at rows
  obtain ⟨⟨l,u,site,west,east⟩,rest⟩ := rows
  have tree := closed.tree
  rw [show z.entries = [] by simp [SiteData.entries,empty]] at tree
  obtain ⟨_,tree⟩ := tree
  obtain ⟨handle,_,storage⟩ := SplitterFast.fastSplitter.closed_empty tree
  have nd : ((z::tail).flatMap keys).Nodup := by
    rw [← first]
    have both := route.unique
    rw [List.flatMap_append] at both
    cases b
    · exact (List.nodup_append.mp both).1
    exact (List.nodup_append.mp both).2.1
  refine ⟨y,go,⟨⟨storage,handle,empty⟩,?_,⟨l,u,site,west,east⟩,
    (List.nodup_append.mp (show (keys z ++ tail.flatMap keys).Nodup from nd)).1,?_,?_,rad,
    replacement_order edit pts,slice⟩,rest,nd⟩
  · change Split y.heap _ _
    rw [heap,hp,storage,Finmap.empty_union];exact sp
  · change y.reg (win 32) = _
    rw [reg,cur,route.heads,first];rfl
  change Path y.heap (y.reg (win 1)) (y.reg (win 0)) _
  rw [heap,start,stop];exact path

theorem openRoutedHead_runs
    (out : ReplacementSides r I J K G b p xs u u' f x data a lo hi zs v t)
    (first : side zs b = z :: tail) (empty : z.inner = [])
    (edit : PerturbedEdit I K b p xs J G false) (pts : vs.map Loc.point = packet false b xs)
    (path : Path s.heap (s.reg (win 27)) (s.reg (win 26)) vs)
    (hp : s.heap = t.heap) (cur : s.reg (win (head b)) = t.reg (win (head b)))
    (opp : w.lane = data.lane (!b)) (west : s.reg (win 17) = .ptr w.lo.node)
    (east : s.reg (win 18) = .ptr w.hi.node) :
    ∃ y work g rest, (openRoutedHead b).Runs s y (28+work) (s.size+2*xs.length+1) ∧
      y.reg (win 4) = front (tail.map SiteData.addr) ∧ Rows y.heap tail ∧
      Built y.heap z g rest (front (tail.map SiteData.addr)) vs (data.lane (!b)) 0 b work ∧
      work ≤ (treeRate+112)*(1+xs.length) ∧
      ∃ q : SiteData, q.polarity = b ∧ q.inner = vs ∧ q.closed = false ∧
        (∃ l u n, FingerTree24SplitJoin.Rep q.handle l u q.entries n q.storage) ∧
        work + archiveReserve (data.archive false) + archiveReserve (data.archive true) +
          archiveReserve (q::tail) + archiveReserve (side zs (!b)) ≤
            x.reserve + C_win_res * (1+xs.length) := by
  obtain ⟨_,g,_,_,sp,_,_,route,lanes,sites,_⟩ := out.result
  have rd : guards (windowBank s) w := by
    refine ⟨?_,west,east⟩
    change ∃ j, TaggedLane.Tagged s.heap _ j
    rw [hp,opp];exact (lanes.paths _).2.1
  obtain ⟨m,one,input,more,nd⟩ := buildInput_of_routed sp route first (sites b z (by simp [first]))
    empty edit pts path hp cur rd
  obtain ⟨y,work,two,next,built,rest,fee⟩ := openDirectPacketHead_runs input more nd b
  have len : vs.length = xs.length := by simpa [packet] using congrArg List.length pts
  rw [len] at two fee
  rw [opp] at built
  obtain ⟨q,pol,body,open_,pay,tree⟩ := built.payment
  have sz := one.output_size
  refine ⟨y,work,g,_,(Routine.seq_runs (win 8) one two).mono (by omega) (by omega),
    next,rest,built,fee,q,pol,body,open_,tree,?_⟩
  have credit := pay.bound
  rw [len] at credit
  have old := route.reserve
  have total : archiveReserve (side zs b) + archiveReserve (side zs (!b)) =
      archiveReserve (side zs false) + archiveReserve (side zs true) := by
    cases b <;> simp [Nat.add_comm]
  rw [Nat.add_assoc _ (archiveReserve (side zs false)),← total,first] at old
  have eq (d) : data.archive d = exterior v (x.archive d) := lanes.archives d
  rw [eq,eq]
  simp only [archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at old credit ⊢
  omega

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
