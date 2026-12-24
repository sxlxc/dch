module

public import DCH.Parametric.BaseQueryMachine
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! A shared read-only image of the first bootstrap's hierarchy. The
layout computes header addresses before installing the pages that refer
to them. Each header points to its own page and both incremental indexes. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.BaseQuerySnapshot
open IntervalTree BTree Sentinels Sentinels.Symbolic RecordKeys PointerMachine Parametric
open RecordKeys.VerticalPathMachine (nodeId Kept)
open RecordKeys.QueryPageMachine (fresh insert_fresh materialize materialize_spec selected directory)
open BTree.Addressed.DirectoryMachine (Stored row)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

private theorem next (h : Heap 4) (r : Fin 4 → Word) :
    fresh (h.insert (fresh h) r) = fresh h+1 := by
  have keys : (h.insert (fresh h) r).keys = insert (fresh h) h.keys := by
    ext i
    simp [Finmap.mem_keys]
  change (h.insert (fresh h) r).keys.sup Nat.succ = _
  rw [keys,Finset.sup_insert]
  exact Nat.max_eq_left (Nat.le_succ _)

def verticalRows : Incremental.Tree → ℕ
  | .nil => 2
  | .node _ l v r => match v.prev with
    | none => verticalRows r
    | some _ => verticalRows r + verticalRows l + 1

private theorem vertical_next (h : Heap 4) (t : Incremental.Tree) (best : Option Point) :
    fresh (Incremental.VerticalMachine.image h best t).heap = fresh h + verticalRows t := by
  induction t generalizing h best with
  | nil => simp only [Incremental.VerticalMachine.image,Incremental.VerticalMachine.leaf,verticalRows]; rw [next,next]
  | node c l v r il ir =>
    cases pv : v.prev <;> simp only [Incremental.VerticalMachine.image,Incremental.VerticalMachine.fork,verticalRows,pv]
    · exact ir ..
    · rw [next,il,ir]; omega

private theorem contact_next (h : Heap 4) (t : Incremental.Tree) (best : Option Point) :
    fresh (Incremental.ContactMachine.image h best t).1 = fresh h + (3*t.size+1) := by
  induction t generalizing h best with
  | nil => simp [Incremental.ContactMachine.image,RBTree.RBNode.size,next]
  | node c l v r il ir =>
    simp only [Incremental.ContactMachine.image,RBTree.RBNode.size]
    rw [next,next,ir,il]; omega

def pageRows {α : Type} : RecordKeys.Page α → ℕ
  | .tip _ => 1
  | .fork _ _ _ _ l r => pageRows l + pageRows r + 1

private theorem page_next {α : Type} (addr : α → ℕ) (h : Heap 4) (p : RecordKeys.Page α) :
    fresh (materialize addr h p).1 = fresh h + pageRows p := by
  induction p generalizing h with
  | tip => simp [materialize,pageRows,next]
  | fork _ _ _ _ l r il ir =>
    simp only [materialize,pageRows]
    rw [next,ir,il]; omega

abbrev Node := (k : ℕ) × RecordKeys.Tree k

def children {α : Type} : RecordKeys.Page α → List α
  | .tip v => [v.data]
  | .fork _ _ _ _ l r => children l ++ children r

def treeNodes (k : ℕ) (t : RecordKeys.Tree k) : List Node :=
  match k,t with
  | 0,t => [⟨0,t⟩]
  | n+1,t => ⟨n+1,t⟩ :: (children t.2.dir).flatMap (treeNodes n)

def nodes : RecordKeys.Root → List Node
  | .empty => []
  | .live k t => treeNodes k t

def name (n : Node) := nodeId n.1 n.2

def nodePageRows : Node → ℕ
  | ⟨0,_⟩ => 0
  | ⟨_+1,t⟩ => pageRows t.2.dir

def pageImage (addr : ℕ → ℕ) (h : Heap 4) : Node → Heap 4 × Word
  | ⟨0,_⟩ => (h,.nil)
  | ⟨k+1,t⟩ =>
    let (out,i) := materialize (fun c => addr (nodeId k c)) h t.2.dir
    (out,.ptr i)

def PageAt (addr : ℕ → ℕ) (h : Heap 4) (w : Word) : Node → Prop
  | ⟨0,_⟩ => w=.nil
  | ⟨k+1,t⟩ => ∃ i, w=.ptr i ∧ Stored (fun c => addr (nodeId k c.data)) h (directory t.2.dir) i

private theorem PageAt.mono {addr h w n} (ok : PageAt addr h w n) {h'} (keep : Kept h h') :
    PageAt addr h' w n := by
  obtain ⟨k,t⟩ := n
  cases k with
  | zero => exact ok
  | succ k => obtain ⟨i,ptr,stored⟩ := ok; exact ⟨i,ptr,stored.mono keep⟩

private theorem page_spec (addr : ℕ → ℕ) (h : Heap 4) (n : Node) :
    let z := pageImage addr h n
    PageAt addr z.1 z.2 n ∧ Kept h z.1 ∧ fresh z.1=fresh h+nodePageRows n := by
  obtain ⟨k,t⟩ := n
  cases k with
  | zero => exact ⟨rfl,fun _ _ lk => lk,rfl⟩
  | succ k =>
    have s := materialize_spec (fun c => addr (nodeId k c)) h t.2.dir
    exact ⟨⟨_,rfl,s.1⟩,s.2.1,page_next ..⟩

def sid (db : ℕ → Incremental.Tree) (n : Node) := db (name n)

def beforeHeader (db : ℕ → Incremental.Tree) (n : Node) :=
  verticalRows (sid db n) + (3*(sid db n).size+1) + nodePageRows n

/-- The next header follows two incremental indexes and its routing page. -/
def addresses (db : ℕ → Incremental.Tree) (start : ℕ) : List Node → ℕ → ℕ
  | [] => fun _ => 0
  | n::ns =>
    let here := start + beforeHeader db n
    Function.update (addresses db (here+1) ns) (name n) here

structure NodeAt (db : ℕ → Incremental.Tree) (addr : ℕ → ℕ) (h : Heap 4) (n : Node) : Prop where
  page : ∃ hdr, h.lookup (addr (name n))=some hdr ∧ PageAt addr h (hdr 0) n
  vertical : ∀ S, Incremental.Rep (sid db n) S → Incremental.VerticalMachine.At h (addr (name n)) S
  contact : Incremental.ContactMachine.AtTree h (addr (name n)) (sid db n)

theorem NodeAt.mono {db addr h n} (ok : NodeAt db addr h n) {k} (keep : Kept h k) :
    NodeAt db addr k n := by
  obtain ⟨hdr,lk,pg⟩ := ok.page
  exact ⟨⟨hdr,keep _ _ lk,pg.mono keep⟩,fun S r => (ok.vertical S r).mono keep,ok.contact.mono keep⟩

def putNode (db : ℕ → Incremental.Tree) (addr : ℕ → ℕ) (h : Heap 4) (n : Node) :=
  let v := Incremental.VerticalMachine.image h none (sid db n)
  let c := Incremental.ContactMachine.image v.heap none (sid db n)
  let p := pageImage addr c.1 n
  p.1.insert (fresh p.1) (row p.2 (.ptr v.root) (.ptr c.2) .nil)

private theorem putNode_spec (db : ℕ → Incremental.Tree) (addr : ℕ → ℕ) (h : Heap 4) (n : Node)
    (loc : addr (name n)=fresh h+beforeHeader db n) :
    let k := putNode db addr h n
    NodeAt db addr k n ∧ Kept h k ∧ fresh k=fresh h+beforeHeader db n+1 := by
  let t := sid db n
  let v := Incremental.VerticalMachine.image h none t
  let c := Incremental.ContactMachine.image v.heap none t
  let p := pageImage addr c.1 n
  let hdr := row p.2 (.ptr v.root) (.ptr c.2) .nil
  obtain ⟨vertical,kv,_⟩ := Incremental.VerticalMachine.image_spec h none t
  obtain ⟨contact,kc,_⟩ := Incremental.ContactMachine.image_spec v.heap none t
  obtain ⟨page,kp,fp⟩ := page_spec addr c.1 n
  obtain ⟨kept,_⟩ := insert_fresh p.1 hdr
  have pc : fresh p.1=fresh h+beforeHeader db n := by
    rw [show fresh p.1=fresh c.1+nodePageRows n from fp,
      show fresh c.1=fresh v.heap+(3*t.size+1) from contact_next ..,
      show fresh v.heap=fresh h+verticalRows t from vertical_next ..]
    simp [beforeHeader,t,Nat.add_assoc]
  have cell : (p.1.insert (fresh p.1) hdr).lookup (addr (name n))=some hdr := by
    rw [loc,←pc]; exact Finmap.lookup_insert _
  have ck : Kept c.1 (putNode db addr h n) := fun i r lk => kept i r (kp i r lk)
  have vk : Kept v.heap (putNode db addr h n) := fun i r lk => ck i r (kc i r lk)
  refine ⟨⟨⟨hdr,cell,page.mono kept⟩,?_,⟨c.2,hdr,cell,rfl,contact.mono ck⟩⟩,
    fun i r lk => vk i r (kv i r lk),?_⟩
  · intro S valid
    exact ⟨t,v.root,v.dir,hdr,valid,cell,rfl,vertical.stored.mono vk,vertical.height,
      fun x => vk _ _ (vertical.returns x)⟩
  · change fresh (p.1.insert (fresh p.1) hdr)=_
    rw [next,pc]

def build (db : ℕ → Incremental.Tree) (addr : ℕ → ℕ) (h : Heap 4) : List Node → Heap 4
  | [] => h
  | n::ns => build db addr (putNode db addr h n) ns

private theorem build_spec (db : ℕ → Incremental.Tree) (addr : ℕ → ℕ) (h : Heap 4) (ns : List Node)
    (uniq : (ns.map name).Nodup)
    (agrees : ∀ i∈ns.map name,addr i=addresses db (fresh h) ns i) :
    let k := build db addr h ns
    Kept h k ∧ ∀ n∈ns, NodeAt db addr k n := by
  induction ns generalizing h with
  | nil => exact ⟨fun _ _ lk => lk,by simp⟩
  | cons n ns ih =>
    obtain ⟨apart,dist⟩ := List.nodup_cons.mp uniq
    have head := agrees (name n) (by simp)
    simp only [addresses,Function.update_self] at head
    obtain ⟨ok,kh,clock⟩ := putNode_spec db addr h n head
    obtain ⟨kt,tail⟩ := ih (putNode db addr h n) dist (by
      intro i hi
      have ne : i≠name n := fun e => apart (e ▸ hi)
      rw [agrees i (List.mem_cons_of_mem _ hi),clock]
      exact Function.update_of_ne ne ..)
    exact ⟨fun i r lk => kt i r (kh i r lk),fun m hm => (List.mem_cons.mp hm).elim
      (fun e => e ▸ ok.mono kt) (tail m)⟩

private theorem selected_mem {α : Type} (x : WithTop ℝ) (p : RecordKeys.Page α) :
    (selected x p).ret.data ∈ children p := by
  induction p with
  | tip a => exact List.mem_singleton_self _
  | fork lo hi a b l r il ir =>
    simp only [selected,directory,Addressed.DirectoryMachine.selectChild,Addressed.branch] at *
    split <;> simp_all [children]

private theorem descend_rep (db : ℕ → Incremental.Tree) (addr : ℕ → ℕ) (heap : Heap 4)
    (k : ℕ) (t : RecordKeys.Tree k) (all_ : ∀ n∈treeNodes k t,NodeAt db addr heap n) :
    RecordKeys.VerticalPathMachine.Rep addr heap k t := by
  induction k with
  | zero => exact (all_ ⟨0,t⟩ (by simp [treeNodes])).page
  | succ k ih =>
    obtain ⟨hdr,ptr,pg⟩ := (all_ ⟨k+1,t⟩ (by simp [treeNodes])).page
    obtain ⟨i,link,store⟩ := pg
    refine ⟨hdr,i,ptr,link,store,fun x => ih _ (fun n hn => all_ n ?_)⟩
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,selected_mem _ _,hn⟩)

def rootWord (addr : ℕ → ℕ) : RecordKeys.Root → Word
  | .empty => .nil
  | .live k t => .ptr (addr (nodeId k t))

/-- A finite heap containing every routing and secondary index. The same
image answers every slope and contact point. Its addresses depend only on
the resident tree shapes and routing page sizes. -/
theorem snapshot (db : ℕ → Incremental.Tree) (h : Heap 4) (r : RecordKeys.Root)
    (unique : ((nodes r).map name).Nodup) :
    let addr := addresses db (fresh h) (nodes r)
    let k := build db addr h (nodes r)
    Kept h k ∧ (∀ n∈nodes r,NodeAt db addr k n) ∧
      ∀ s : RecordKeys.VerticalPathMachine.Mem, s.heap=k → s.reg 0=rootWord addr r →
        RecordKeys.VerticalPathMachine.RootRep addr s r := by
  let addr := addresses db (fresh h) (nodes r)
  have ⟨kept,table⟩ := build_spec db addr h (nodes r) unique (fun _ _ => rfl)
  refine ⟨kept,table,?_⟩
  intro s heap ptr
  cases r with
  | empty => exact ptr
  | live k t => exact ⟨ptr,heap ▸ descend_rep db addr _ k t table⟩

private theorem children_named {α β : Type} (tag : Point → ℕ) (f : α → β) (p : Symbolic.Page α) :
    children (RecordKeys.Page.named tag f p)=p.items.map (fun c => f c.data) := by
  induction p <;> simp_all [RecordKeys.Page.named,children,Symbolic.Page.items,RecordKeys.Item.named]

private theorem names_named (tag : Point → ℕ) (k : ℕ) (t : Symbolic.Tree k) :
    (treeNodes k (treeNamed tag k t)).map name = Symbolic.nodes k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [treeNodes,treeNamed,RecordKeys.Store.named,name,nodeId,children_named,
      List.map_flatMap,List.flatMap_map,ih,Symbolic.nodes]

theorem root_names (tag : Point → ℕ) (r : Symbolic.Root) :
    ((nodes (RecordKeys.Root.named tag r)).map name)=r.nodes := by
  cases r with | empty => rfl | live k t => exact names_named tag k t

theorem layout_names (r : Addressed.Root) : r.layout.names=r.labels := by
  have names_ (k : ℕ) (t : Addressed.Tree k) : (Addressed.route k t).layout.names=Addressed.labels k t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change t.1 :: _ = t.1 :: _
      rw [Cached.page_names]
      exact congrArg (List.cons t.1) (List.flatMap_congr (fun c _ => ih c.data))
  cases r with | empty => rfl | live k t => exact names_ k t

private theorem represented {H D} {hp : VerticalHeap H D} {cap : ℕ} (l : Layout ℕ)
    (h : ℕ → H) (B : ℕ → Finset Point)
    (rep : Resident.Rep hp cap (l.resident h) (l.materialize B)) :
    ∀ i∈l.names,∃ n≤cap, hp.rep (h i) (B i) n := by
  induction l with
  | stop => simp [Layout.names]
  | slot i s ih =>
    cases rep with | slot localRep small sub =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl|rest
      · exact ⟨_,small,localRep⟩
      · exact ih sub j rest
  | cut k l r il ir =>
    cases rep with | cut _ left right =>
      intro i hi
      exact (List.mem_append.mp hi).elim (il left i) (ir right i)

theorem resident_rep {H D j} {hp : VerticalHeap H D} {S tag epoch}
    (geom : QueryRep j hp S tag epoch) (i : ℕ) (hi : i∈epoch.tree.root.nodes) :
    ∃ n≤j^4, hp.rep (epoch.db.heaps i).heap (BucketMemory.contents epoch.db i) n := by
  apply represented _ _ _ geom.residents i
  simpa only [Sentinels.decoded_names,layout_names,Symbolic.Root.nodes_real] using hi

theorem unique_of_shadow {H D j} {hp : VerticalHeap H D} {S tag epoch η}
    (w : Witness j hp S tag epoch η) : epoch.tree.root.nodes.Nodup := by
  have rt : epoch.tree.root.real tag η=w.shadow.endpoints.root := congrArg (fun a => a.endpoints.root) w.state
  rw [←Symbolic.Root.nodes_real tag η,rt]
  exact w.rep.tree.2.1

private theorem ids_on_paths (q : WithTop ℝ) (k : ℕ) (t : RecordKeys.Tree (k+1)) :
    ∀ n∈treeNodes k (selected q t.2.dir).ret.data,
      n∈treeNodes (k+1) t := by
  intro n hn
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,selected_mem q _,hn⟩)

private theorem path_mem (x : ℝ) (k : ℕ) (t : RecordKeys.Tree k) :
    ∀ i∈VerticalPathMachine.path x k t, i ∈ (treeNodes k t).map name := by
  induction k with
  | zero => exact fun i hi => hi
  | succ k ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|sub
    · exact List.mem_cons_self
    · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (ih _ _ sub)
      exact List.mem_map_of_mem (ids_on_paths (↑x) k t _ hn)

private theorem visits_mem (look : ℕ → Cslib.Algorithms.Lean.TimeM ℕ (Option Point))
    (q : Point) (k : ℕ) (t : RecordKeys.Tree k) (a : Option Point) :
    ∀ i∈ContactQueryMachine.visits look q k t a, i ∈ (treeNodes k t).map name := by
  induction k generalizing a with
  | zero => exact fun i hi => hi
  | succ k ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|sub
    · exact List.mem_cons_self
    · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (ih _ _ _ sub)
      exact List.mem_map_of_mem (ids_on_paths _ k t _ hn)

theorem path_nodes (rt : RecordKeys.Root) (x : ℝ) : ∀ i∈VerticalPathMachine.rootPath x rt,i∈(nodes rt).map name := by
  cases rt with
  | empty => simp [VerticalPathMachine.rootPath]
  | live h t => exact path_mem x h t

theorem visit_nodes (rt : RecordKeys.Root) (look : ℕ→Cslib.Algorithms.Lean.TimeM ℕ (Option Point)) (q : Point) :
    ∀ i∈ContactQueryMachine.rootVisits look q rt,i∈(nodes rt).map name := by
  cases rt with
  | empty => simp [ContactQueryMachine.rootVisits]
  | live h t => exact visits_mem look q h t none

private theorem addr_bounds (db : ℕ → Incremental.Tree) (ns : List Node) (z : ℕ) :
    ∀ i∈ns.map name,z≤addresses db z ns i := by
  induction ns generalizing z with
  | nil => simp
  | cons n ns ih =>
    intro i hi
    by_cases e : i=name n
    · subst i; simp [addresses]
    · have sub := ih (z+beforeHeader db n+1) i ((List.mem_cons.mp hi).resolve_left e)
      rw [addresses,Function.update_of_ne e];omega

private theorem addr_inj (db : ℕ → Incremental.Tree) (ns : List Node) (z : ℕ) :
    Set.InjOn (addresses db z ns) {i | i ∈ ns.map name} := by
  induction ns generalizing z with
  | nil => simp [Set.InjOn]
  | cons n ns ih =>
    intro i hi j hj eq
    change i∈name n :: ns.map name at hi
    change j∈name n :: ns.map name at hj
    by_cases ei : i=name n <;> by_cases ej : j=name n
    · exact ei.trans ej.symm
    · have bd := addr_bounds db ns (z+beforeHeader db n+1) j ((List.mem_cons.mp hj).resolve_left ej)
      simp [addresses,ei,ej] at eq;omega
    · have bd := addr_bounds db ns (z+beforeHeader db n+1) i ((List.mem_cons.mp hi).resolve_left ei)
      simp [addresses,ei,ej] at eq;omega
    · apply ih _ ((List.mem_cons.mp hi).resolve_left ei) ((List.mem_cons.mp hj).resolve_left ej)
      simpa [addresses,ei,ej] using eq

private theorem page_count {α : Type} (p : RecordKeys.Page α) :
    pageRows p+1=2*QueryPageMachine.leaves p := by
  induction p <;> simp_all [pageRows,QueryPageMachine.leaves]; omega

private theorem page_card (addr : ℕ → ℕ) (h : Heap 4) (n : Node) :
    (pageImage addr h n).1.keys.card=h.keys.card+nodePageRows n := by
  obtain ⟨k,t⟩ := n
  cases k with
  | zero => rfl
  | succ k =>
    have size := (materialize_spec (fun c => addr (nodeId k c)) h t.2.dir).2.2
    have cost := page_count t.2.dir
    change (materialize _ h t.2.dir).1.keys.card=_
    change _=h.keys.card+pageRows t.2.dir
    omega

/-- Row budget of one resident, including its incremental search trees,
the bounded-degree directory, and the common header. -/
def rowBudget (db : ℕ → Incremental.Tree) (n : Node) :=
  6*(sid db n).size + 4 + nodePageRows n

theorem build_card (db : ℕ → Incremental.Tree) (addr : ℕ → ℕ) (h : Heap 4) (ns : List Node) :
    (build db addr h ns).keys.card ≤ h.keys.card+(ns.map (rowBudget db)).sum := by
  induction ns generalizing h with
  | nil => simp [build]
  | cons n ns ih =>
    let t := sid db n
    let v := Incremental.VerticalMachine.image h none t
    let c := Incremental.ContactMachine.image v.heap none t
    let p := pageImage addr c.1 n
    let hdr := row p.2 (.ptr v.root) (.ptr c.2) .nil
    have sv : v.heap.keys.card≤h.keys.card+3*t.size+2 := (Incremental.VerticalMachine.image_spec h none t).2.2
    have sc : c.1.keys.card=v.heap.keys.card+3*t.size+1 := (Incremental.ContactMachine.image_spec v.heap none t).2.2
    have sp : p.1.keys.card=c.1.keys.card+nodePageRows n := page_card ..
    have sn : (putNode db addr h n).keys.card=p.1.keys.card+1 := (insert_fresh p.1 hdr).2
    have rest := ih (putNode db addr h n)
    simp only [build,List.map_cons,List.sum_cons]
    change _≤h.keys.card+(6*t.size+4+nodePageRows n+_)
    omega

open BTree.Addressed.DirectoryMachine (Ratio)

/-- A single image of a geometric base epoch supports both query programs
on arbitrary inputs. Distinct logical labels follow from each maintained
shadow via `unique_of_shadow`. The caller's existing records are preserved. -/
theorem epoch_snapshot {j S tag epoch} (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (distinct : epoch.tree.root.nodes.Nodup) (h : Heap 4) :
    let T := 40*((36*baseHeap.factor+13)*j)
    let db := fun i => (epoch.db.heaps i).heap.chain
    let ns := nodes (RecordKeys.Root.named tag epoch.tree.root)
    ∃ k root, Kept h k ∧ k.keys.card ≤ h.keys.card+(ns.map (rowBudget db)).sum ∧
      (∀ (s : VerticalFold.Mem 3) (q : Ratio), s.heap=k → s.base.reg 0=root →
        s.base.reg 1=.scalar q.num → s.base.reg 2=.scalar q.den →
        ∃ u ans, BaseQueryMachine.program.Runs s u (35+123*T) (s.size+T) ∧
          PointReply (K:=2) (VerticalFold.mergeMem u.base) ans ∧ DirectionalAnswer S q.value ans ∧ u.heap=k) ∧
      (∀ (s : ContactQueryMachine.Mem 9) (q : Point), s.heap=k → s.base.reg 0=root →
        s.base.reg 1=.scalar q.1 → s.base.reg 2=.scalar q.2 →
        ∃ u ans, BaseQueryMachine.contactProgram.Runs s u (20+110*T) s.size ∧ u.heap=k ∧
          PointReply (K:=7) u.base ans ∧ ((Envelope.activity S q).Nonempty → BoundAnswer S q ans)) := by
  let rt := RecordKeys.Root.named tag epoch.tree.root
  let db := fun i => (epoch.db.heaps i).heap.chain
  let ns := nodes rt
  let addr := addresses db (fresh h) ns
  let k := build db addr h ns
  have labels : ns.map name=epoch.tree.root.nodes := root_names ..
  obtain ⟨kept,table,root⟩ := snapshot db h rt (labels ▸ distinct)
  let active : Set ℕ := {i | i∈ns.map name}
  let sets := fun a => BucketMemory.contents epoch.db (Function.invFunOn addr active a)
  have sets_ok {i : ℕ} (hi : i∈ns.map name) : sets (addr i)=BucketMemory.contents epoch.db i :=
    congrArg (BucketMemory.contents epoch.db) ((addr_inj db ns (fresh h)).leftInvOn_invFunOn hi)
  refine ⟨k,rootWord addr rt,kept,build_card ..,?_,?_⟩
  · intro s q heap atRoot x y
    have good : VerticalQueryMachine.RootAt addr s.base rt := root _ heap atRoot
    have ix (i : ℕ) (hi : i∈VerticalPathMachine.rootPath q.value rt) :
        Incremental.VerticalMachine.At s.heap (addr i) (sets (addr i)) ∧
        ∃ n≤j^4, baseHeap.rep (epoch.db.heaps i).heap (sets (addr i)) n := by
      have inside : i∈ns.map name := path_nodes rt q.value i hi
      obtain ⟨desc,bel,id⟩ := List.mem_map.mp inside
      obtain ⟨n,bound,rep⟩ := resident_rep geom i (labels ▸ inside)
      rw [sets_ok inside,heap]
      refine ⟨?_,n,bound,rep⟩
      subst i
      exact (table _ bel).vertical _ rep.2.2.2.2.1
    simpa only [heap] using BaseQueryMachine.query_epoch geom q s addr sets good x y ix
  · intro s q heap atRoot x y
    have good : VerticalPathMachine.RootRep addr (ContactQueryMachine.low s.base) rt := root _ heap atRoot
    let look := fun i => baseHeap.contact (epoch.db.heaps i).heap q
    have ix (i : ℕ) (hi : i∈ContactQueryMachine.rootVisits look q rt) :
        Incremental.ContactMachine.AtTree s.heap (addr i) (db i) := by
      have inside : i∈ns.map name := visit_nodes rt look q i hi
      obtain ⟨desc,bel,rfl⟩ := List.mem_map.mp inside
      rw [heap]
      exact (table _ bel).contact
    simpa only [heap] using BaseQueryMachine.contact_epoch geom q s addr good ⟨x,y⟩ ix

end DCH.Primal.Physical.BaseQuerySnapshot
