module

public import DCH.Incremental.VerticalMachine
public import DCH.Incremental.Contact
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! A bounded-record image of the incremental tree for right-contact queries.
The search compares the slope to the query against the incoming edge at
each visited vertex. Each terminal contains its path's last accepted point. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental.ContactMachine
open PointerMachine Merger Merger.Physical.BridgeCode IntervalTree
open IntervalTree.BTree.Addressed.DirectoryMachine
open IntervalTree.Sentinels.Symbolic.RecordKeys.QueryPageMachine (fresh insert_fresh)
open FingerTree.ReadCode.Block (Heap)
open Primal.Physical.VerticalFold (SmallReply smallPort)
open scoped Classical

abbrev Mem := PointerMachine.Store 12 4
abbrev Code := Script 12 4

def terminal : Option Point → Fin 4 → Word
  | none => row (.scalar 0) .nil .nil .nil
  | some p => row (.scalar 0) (.scalar 0) (.scalar p.1) (.scalar p.2)

def edge (v : Merger.Neighbors) := v.prev.map (fun p => VerticalMachine.edgeRatio p v.point)

/-- Internal metadata caches the two coordinates and the incoming edge's
homogeneous slope. A missing predecessor has a nil numerator. -/
def vertex (v : Merger.Neighbors) := row (.scalar v.point.1) (.scalar v.point.2)
  (((edge v).map (fun z => Word.scalar z.num)).getD .nil)
  (((edge v).map (fun z => Word.scalar z.den)).getD .nil)

def header (data left right : ℕ) := row (.scalar 1) (.ptr data) (.ptr left) (.ptr right)

inductive Stored (h : Heap 4) : Tree → Option Point → ℕ → Prop
  | nil {best a} (cell : h.lookup a = some (terminal best)) : Stored h .nil best a
  | node {color l v r best a b c d}
      (root : h.lookup a = some (header b c d)) (data : h.lookup b = some (vertex v))
      (left : Stored h l best c) (right : Stored h r (some v.point) d) : Stored h (.node color l v r) best a

theorem Stored.mono {h k : Heap 4} (extend : ∀ i row, h.lookup i = some row → k.lookup i = some row)
    {t best a} (s : Stored h t best a) : Stored k t best a := by
  induction s with
  | nil lk => exact .nil (extend _ _ lk)
  | node top data _ _ ih₁ ih₂ => exact .node (extend _ _ top) (extend _ _ data) ih₁ ih₂

def image (h : Heap 4) (best : Option Point) : Tree → Heap 4 × ℕ
  | .nil => (h.insert (fresh h) (terminal best), fresh h)
  | .node _ l v r =>
    let (h₁,a) := image h best l
    let (h₂,b) := image h₁ (some v.point) r
    let d := fresh h₂
    let h₃ := h₂.insert d (vertex v)
    let i := fresh h₃
    (h₃.insert i (header d a b), i)

theorem image_spec (h : Heap 4) (best : Option Point) (t : Tree) :
    let (k,a) := image h best t
    Stored k t best a ∧ (∀ i row, h.lookup i=some row → k.lookup i=some row) ∧
      k.keys.card = h.keys.card + 3*t.size+1 := by
  induction t generalizing best h with
  | nil => exact ⟨.nil (Finmap.lookup_insert _),(insert_fresh ..).1,(insert_fresh ..).2⟩
  | node color l v r il ir =>
    let L := image h best l
    let R := image L.1 (some v.point) r
    let h₃ := R.1.insert (fresh R.1) (vertex v)
    obtain ⟨left,eL,szL⟩ := il h best
    obtain ⟨right,eR,szR⟩ := ir L.1 (some v.point)
    obtain ⟨ed,szd⟩ := insert_fresh R.1 (vertex v)
    obtain ⟨eh,szh⟩ := insert_fresh h₃ (header (fresh R.1) L.2 R.2)
    refine ⟨.node (Finmap.lookup_insert _) (eh _ _ (Finmap.lookup_insert _)) (((left.mono eR).mono ed).mono eh)
      ((right.mono ed).mono eh), fun i row lk => eh i row (ed i row (eR i row (eL i row lk))),?_⟩
    change _ = h.keys.card+3*(l.size+r.size+1)+1
    rw [szh]; change h₃.keys.card = R.1.keys.card+1 at szd
    change R.1.keys.card = L.1.keys.card+3*r.size+1 at szR
    change L.1.keys.card = h.keys.card+3*l.size+1 at szL
    omega

/-- The query stays on ports 1–2 until a terminal writes its reply. -/
def prepare : Code := ops [.assignment (.constant 0 3),.assignment (.clear 9),.read 0 0 4]
def leftChild : Code := load 0 2 0
def rightChild : Code := load 0 3 0

/-- For a vertex strictly left of the query, compare its outgoing query
slope to the incoming slope by cross multiplication. Equality goes left. -/
def oriented : Code := .seq (ops [.read 5 1 7,.read 5 3 10,
  .assignment (.arithmetic .sub 2 7 7),.assignment (.arithmetic .mul 7 10 7),
  .assignment (.arithmetic .sub 1 6 6),.assignment (.arithmetic .mul 6 8 6)])
  (.branch (.less 7 6) rightChild leftChild)

def descend : Code := .seq (ops [.read 0 1 5,.read 5 0 6]) (.branch (.less 6 1)
  (.seq (load 5 2 8) (.branch (.equal 8 9) rightChild oriented)) leftChild)

def visit : Code := .seq descend (load 0 0 4)
def search : Routine 12 4 := .repeatWhile (.less 3 4) 0 (visit.code 0)
def reply : Code := ops [.read 0 2 1,.read 0 3 2,.read 0 1 0]
def program : Routine 12 4 := .seq 0 (prepare.code 0) (.seq 0 search (reply.code 0))

private def tag : Tree → Word | .nil => .scalar 0 | .node .. => .scalar 1
private def Args (s : Mem) (q : Point) := s.reg 1 = .scalar q.1 ∧ s.reg 2 = .scalar q.2 ∧
  s.reg 3 = .scalar 0 ∧ s.reg 9 = .nil

private theorem Stored.tag_read {h t a best} (s : Stored h t best a) :
    ∃ row, h.lookup a = some row ∧ row 0 = tag t := by
  cases s with
  | nil lk => exact ⟨_,lk,by cases best <;> rfl⟩
  | node lk _ _ _ => exact ⟨_,lk,rfl⟩

private theorem descend_exec (s : Mem) (q : Point) (v : Merger.Neighbors) (a b c d : ℕ) (args : Args s q)
    (ptr : s.reg 0 = .ptr a) (lk : s.heap.lookup a = some (header b c d)) (data : s.heap.lookup b = some (vertex v)) :
    ∃ u, descend.exec s = some u ∧ u.reg 0 = .ptr (if keep true q v then d else c) ∧
      Args u q ∧ u.heap = s.heap := by
  obtain ⟨qx,qy,zero,null⟩ := args
  let m := (s.put 5 (.ptr b)).put 6 (.scalar v.point.1)
  have pre : (ops [.read 0 1 5,.read 5 0 6]).exec s = some m := by
    simp [ops,Script.exec,Atom.exec,Store.put,Function.update,ptr,lk,data,header,vertex,row,m]
  have left (w : Mem) (cursor : w.reg 0 = .ptr a) (heap : w.heap = s.heap) :
      leftChild.exec w = some (w.put 0 (.ptr c)) := by simp [leftChild,load,Script.exec,Atom.exec,cursor,heap,lk,header,row]
  have right (w : Mem) (cursor : w.reg 0 = .ptr a) (heap : w.heap = s.heap) :
      rightChild.exec w = some (w.put 0 (.ptr d)) := by simp [rightChild,load,Script.exec,Atom.exec,cursor,heap,lk,header,row]
  have mx : m.reg 6 = .scalar v.point.1 := by simp [m,Store.put]
  have mc : m.reg 0 = .ptr a := ptr
  by_cases lt : v.point.1 < q.1
  · cases pv : v.prev with
    | none =>
      let z := m.put 8 .nil
      have init : (load 5 2 8).exec m = some z := by
        simp [load,Script.exec,Atom.exec,m,z,Store.put,Function.update,data,vertex,row,edge,pv]
      refine ⟨z.put 0 (.ptr d),?_,?_,⟨qx,qy,zero,null⟩,rfl⟩
      · have z8 : z.reg 8 = .nil := by simp [z,Store.put]
        simp [descend,Script.exec,Comparison.target,pre,init,mx,show m.reg 1=.scalar q.1 from qx,lt,
          z8,show z.reg 9=.nil from null,right z ptr rfl]
      · simp [keep,key,Merger.Neighbors.withSingleton,pv,lt,Store.put]
    | some p =>
      let cut := VerticalMachine.edgeRatio p v.point
      let z := m.put 8 (.scalar cut.num)
      let l := (q.2-v.point.2)*cut.den
      let r := (q.1-v.point.1)*cut.num
      let w := (((((z.put 7 (.scalar v.point.2)).put 10 (.scalar cut.den)).put 7 (.scalar (q.2-v.point.2))).put 7 (.scalar l)).put 6 (.scalar (q.1-v.point.1))).put 6 (.scalar r)
      have init : (load 5 2 8).exec m = some z := by
        simp [load,Script.exec,Atom.exec,m,z,cut,Store.put,Function.update,data,vertex,row,edge,pv]
      have math : edgeSlope v.point q < edgeSlope p v.point ↔ l < r := by
        rw [←VerticalMachine.edge_value p v.point]; change (q.2-v.point.2)/(q.1-v.point.1) < cut.num/cut.den ↔ _
        rw [div_lt_div_iff₀ (sub_pos.mpr lt) cut.positive]; simp [l,r,mul_comm]
      have calc_ : (ops [.read 5 1 7,.read 5 3 10,.assignment (.arithmetic .sub 2 7 7),
          .assignment (.arithmetic .mul 7 10 7),.assignment (.arithmetic .sub 1 6 6),
          .assignment (.arithmetic .mul 6 8 6)]).exec z = some w := by
        simp [ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,z,m,Store.put,Function.update,
          data,vertex,row,edge,pv,qx,qy,w,l,r,cut]
      have run : descend.exec s = if l < r then some (w.put 0 (.ptr d)) else some (w.put 0 (.ptr c)) := by
        simp [descend,oriented,Script.exec,Comparison.target,pre,mx,show m.reg 1=.scalar q.1 from qx,lt,
          init,show z.reg 8=.scalar cut.num by simp [z,Store.put],show z.reg 9=.nil from null,calc_,
          show w.reg 7=.scalar l by simp [w,Store.put],show w.reg 6=.scalar r by simp [w,Store.put],
          left w ptr rfl,right w ptr rfl]
      by_cases cmp : l < r <;> simp [cmp] at run <;> refine ⟨_,run,?_,⟨qx,qy,zero,null⟩,rfl⟩ <;>
        simp [keep,key,Merger.Neighbors.withSingleton,pv,lt,math,cmp,Store.put]
  · refine ⟨m.put 0 (.ptr c),?_,?_,⟨qx,qy,zero,null⟩,rfl⟩
    · simp [descend,Script.exec,Comparison.target,pre,mx,show m.reg 1=.scalar q.1 from qx,lt,left m mc rfl]
    · simp [keep,key,lt,Store.put]

private def answer (t : Tree) (q : Point) (best : Option Point) :=
  ((boundary true (keep true q) t).1.map Merger.Neighbors.point).or best

private theorem visit_runs {s u : Mem} {t a best q} (rep : Stored s.heap t best a)
    (exec : descend.exec s=some u) (args : Args u q) (heap : u.heap=s.heap) (pos : u.reg 0=.ptr a) :
    ∃ w, (visit.code 0).Runs s w 40 s.size ∧ Args w q ∧ w.heap=s.heap ∧
      w.reg 0=.ptr a ∧ w.reg 4=tag t := by
  obtain ⟨r,lk,word⟩ := rep.tag_read
  let w := u.put 4 (tag t)
  have ev : visit.exec s=some w := by
    simp [visit,exec,load,Script.exec,Atom.exec,pos,heap,lk,word,w]
  exact ⟨w,(visit.sound 0 ev).1.mono (by decide) le_rfl,args,heap,pos,by simp [w,Store.put]⟩

private theorem search_runs (t : Tree) (q : Point) (s : Mem) (best : Option Point) (a : ℕ)
    (rep : Stored s.heap t best a) (args : Args s q) (ptr : s.reg 0=.ptr a) (kind : s.reg 4=tag t) :
    ∃ u i, search.Runs s u (42*(boundary true (keep true q) t).2) s.size ∧ u.heap=s.heap ∧
      u.reg 0=.ptr i ∧ u.heap.lookup i=some (terminal (answer t q best)) := by
  induction t generalizing s best a with
  | nil =>
    cases rep with | nil lk =>
      have no : (Comparison.less 3 4).target s=some false := by simp [Comparison.target,args.2.2.1,kind,tag]
      exact ⟨s,a,(Routine.while_done (reg:=0) (body:=visit.code 0) no).mono (by simp [boundary]) le_rfl,rfl,ptr,lk⟩
  | node color l v r il ir =>
    cases rep with | node root data left right =>
      have go : (Comparison.less 3 4).target s=some true := by norm_num [Comparison.target,args.2.2.1,kind,tag]
      obtain ⟨u,ev,cur,qu,same⟩ := descend_exec s q v _ _ _ _ args ptr root data
      cases hit : keep true q v with
      | false =>
        obtain ⟨w,one,qw,wh,cw,kw⟩ := visit_runs left ev qu same (by simpa [hit] using cur)
        obtain ⟨z,i,tail,zh,cp,ret⟩ := il w best _ (wh ▸ left) qw cw kw
        have sz : w.size=s.size := congrArg (fun h => h.keys.card) wh
        refine ⟨z,i,(Routine.while_step go one tail).mono ?_ (by simp [sz]),zh.trans wh,cp,?_⟩
        · simp [boundary,hit];omega
        · simpa [answer,boundary,hit] using ret
      | true =>
        obtain ⟨w,one,qw,wh,cw,kw⟩ := visit_runs right ev qu same (by simpa [hit] using cur)
        obtain ⟨z,i,tail,zh,cp,ret⟩ := ir w (some v.point) _ (wh ▸ right) qw cw kw
        have sz : w.size=s.size := congrArg (fun h => h.keys.card) wh
        refine ⟨z,i,(Routine.while_step go one tail).mono ?_ (by simp [sz]),zh.trans wh,cp,?_⟩
        · simp [boundary,hit];omega
        · simpa [answer,boundary,hit] using ret

/-- The resident header's third field points to the right-contact index
for this exact chain. The other fields can serve other query programs. -/
def AtTree (h : Heap 4) (i : ℕ) (t : Tree) := ∃ a hdr, h.lookup i=some hdr ∧
  hdr 2=.ptr a ∧ Stored h t none a

theorem AtTree.mono {h k : Heap 4} {i t} (v : AtTree h i t)
    (pres : ∀ j r, h.lookup j=some r → k.lookup j=some r) : AtTree k i t := by
  obtain ⟨a,hdr,lk,ptr,idx⟩ := v
  exact ⟨a,hdr,pres _ _ lk,ptr,idx.mono pres⟩

def At (h : Heap 4) (i : ℕ) (S : Finset Point) := ∃ t, Incremental.Rep t S ∧ AtTree h i t

theorem At.mono {h k : Heap 4} {i S} (v : At h i S)
    (pres : ∀ j r, h.lookup j=some r → k.lookup j=some r) : At k i S := by
  obtain ⟨t,rep,tree⟩ := v
  exact ⟨t,rep,tree.mono pres⟩

def query : Routine 12 4 := .seq 0 ((load 0 2 0).code 0) program

/-- The query allocates no rows and returns the functional result for every
point, including inputs whose activity set is empty. -/
theorem query_runs {s : Mem} {i t} (h : AtTree s.heap i t) (q : Point)
    (ptr : s.reg 0=.ptr i) (x : s.reg 1=.scalar q.1) (y : s.reg 2=.scalar q.2) :
    ∃ u, query.Runs s u (42*(contact t q).time+16) s.size ∧ u.heap=s.heap ∧
      SmallReply (K:=9) u (contact t q).ret := by
  obtain ⟨a,hdr,lk,link,idx⟩ := h
  obtain ⟨cell,root,flag⟩ := idx.tag_read
  let v := s.put 0 (.ptr a)
  let w := ((v.put 3 (.scalar 0)).put 9 .nil).put 4 (tag t)
  have entry : (load 0 2 0 : Code).exec s=some v := by simp [load,Script.exec,Atom.exec,ptr,lk,link,v]
  have init : prepare.exec v=some w := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,v,w,Store.put,Function.update,root,flag]
  obtain ⟨b,j,walk,hb,bp,last⟩ := search_runs t q w none a idx ⟨x,y,rfl,rfl⟩ rfl rfl
  let p := (contact t q).ret
  have atLeaf : b.heap.lookup j=some (terminal p) := by
    simpa [answer,p,contact] using last
  let words := terminal p
  let u := ((b.put 1 (words 2)).put 2 (words 3)).put 0 (words 1)
  have result : reply.exec b=some u := by
    simp [reply,ops,Script.exec,Atom.exec,Store.put,Function.update,bp,atLeaf,u,words]
  have returned : SmallReply (K:=9) u p := by
    cases hp : p <;> simp [SmallReply,smallPort,u,words,hp,terminal,row,Store.put,Function.update]
  have sizeB : b.size=s.size := congrArg (fun h => h.keys.card) hb
  refine ⟨u,(Routine.seq_runs 0 ((load 0 2 0 : Code).sound 0 entry).1 (Routine.seq_runs 0
    (prepare.sound 0 init).1 (Routine.seq_runs 0 walk (reply.sound 0 result).1))).mono ?_ ?_,hb,returned⟩
  · change 1+1+(6+1+(42*_+1+6)) ≤ 42*(_+1)+16
    omega
  · change max s.size (max s.size (max s.size b.size)) ≤ s.size
    simp [sizeB]

theorem query_geometry {s : Mem} {i S} (h : At s.heap i S) (q : Point)
    (ptr : s.reg 0=.ptr i) (x : s.reg 1=.scalar q.1) (y : s.reg 2=.scalar q.2) :
    ∃ u a, query.Runs s u (84*logBudget S.card+100) s.size ∧ u.heap=s.heap ∧
      SmallReply (K:=9) u a ∧ ((Envelope.activity S q).Nonempty → BoundAnswer S q a) := by
  obtain ⟨t,rep,tree⟩ := h
  obtain ⟨u,run,heap,ret⟩ := query_runs tree q ptr x y
  have cost := contact_cost rep q
  exact ⟨u,_,run.mono (by omega) le_rfl,heap,ret,contact_ok rep q⟩

end DCH.Incremental.ContactMachine
