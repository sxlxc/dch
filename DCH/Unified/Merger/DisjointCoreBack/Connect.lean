module
public import DCH.Unified.Merger.DisjointCoreBack.Queue
public import DCH.Unified.Merger.DisjointCoreBack.Install
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow GuardWindowBridge Schedule Queue
open DisjointCoreFront
open Collect (Pair)

structure BoundJob (x : Data) (f : Heap) (z : Job) (p : Pair) (next_ : Word) : Prop where
  box : z.box = Collect.sep p
  left : p.1.query.a p.2.final.left.atIndex = z.l.node
  right : p.1.query.b p.2.final.right.atIndex = z.r.node
  west : p.1.old 8 = .ptr z.a.node
  east : p.1.old 9 = .ptr z.b.node
  link : ∃ r, f.lookup z.box = some r ∧ r 5 = .ptr z.site.addr ∧ r 6 = next_
  header : f.lookup z.site.addr = some (siteRow z.site z.before z.after_)
  vacant : z.site.owner = none
  alone : Away x z.site.addr
  outside : Away x z.box
  ports : z.Ports x

def BoundJobs (x : Data) (f : Heap) : List Job → List Pair → Prop
  | [], [] => True
  | z::zs, p::ps => BoundJob x f z p (boxHead zs) ∧ BoundJobs x f zs ps
  | _,_ => False

variable {x : Data} {f g : Heap} {xs : List Event} {qs : List Ticket} {rs : List SearchResult}
  {zs : List Job} {ps : List Pair}

theorem BoundJobs.pending (a : BoundJobs x f zs ps) (done : Drained xs f g qs rs)
    (sub : ps ⊆ qs.zip rs)
    (off : List.Disjoint (sites zs) (xs.map Event.slot ++ dividers xs)) :
    Pending x g zs ∧ zs.length = ps.length := by
  induction zs generalizing ps with
  | nil => cases ps <;> first | contradiction | exact ⟨trivial,rfl⟩
  | cons z zs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨b,tail⟩ := a
      obtain ⟨r,rd,h,n⟩ := b.link
      obtain ⟨v,lk,w⟩ := done.records p (sub List.mem_cons_self)
      rw [← b.box] at lk w
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      have keep := done.keep z.site.addr
        (fun k => off List.mem_cons_self (List.mem_append_left _ k))
        (fun k => off List.mem_cons_self (List.mem_append_right _ k))
      obtain ⟨more,len⟩ := ih tail (fun _ m => sub (.tail _ m))
        (by intro i m;exact off (.tail _ m))
      refine ⟨⟨⟨⟨_,w,?_,?_,?_,?_,h,n⟩,keep.trans b.header,b.vacant,b.alone,b.outside,b.ports⟩,
        more⟩,by simp [len]⟩
      all_goals simp +decide [Collect.saved,contact,b.left,b.right,b.west,b.east]

def repairBridges := Banks.join bridgeQueueCoreRoutine installBypassesCoreRoutine 8
def ownerArgs (zs : List Job) := Function.update (fun _ : Fin 18 => Word.nil) 16 (boxHead zs)
def repairArgs (s : Mem) (zs : List Job) := Banks.store (queueArgs s).reg (ownerArgs zs) s.heap

open SymbolicBridgeSearch

def contacts (e : Event) :=
  let q := e.query
  (symBridgeLoop q.A q.B q.z q.jump (q.start.size+1) q.start).map fun r =>
    (q.a r.final.left.atIndex,q.b r.final.right.atIndex)

/-- Addresses and ownership for a single event. The search addresses are
computed in the logical model only. Hardware obtains them from the queue. -/
structure Assignment (x : Data) (f : Heap) (z : Job) (e : Event) (next_ : Word) : Prop where
  box : z.box = e.query.sep
  pair : contacts e = some (z.l.node,z.r.node)
  west : e.row 8 = .ptr z.a.node
  east : e.row 9 = .ptr z.b.node
  link : ∃ r, f.lookup z.box = some r ∧ r 5 = .ptr z.site.addr ∧ r 6 = next_
  header : f.lookup z.site.addr = some (siteRow z.site z.before z.after_)
  vacant : z.site.owner = none
  alone : Away x z.site.addr
  outside : Away x z.box
  ports : z.Ports x

def Assignments (x : Data) (f : Heap) : List Job → List Event → Prop
  | [], [] => True
  | z::zs, e::es => Assignment x f z e (boxHead zs) ∧ Assignments x f zs es
  | _,_ => False

structure Wiring (x : Data) (f : Heap) (xs : List Event) (zs : List Job) : Prop where
  unique : (sites zs).Nodup
  boxes : List.Disjoint (zs.map Job.box) (sites zs)
  apart : List.Disjoint (sites zs) (xs.map Event.slot ++ dividers xs)
  free : ∀ i ∈ xs.map Event.slot ++ dividers xs, Away x i
  assignments : Assignments x f zs xs
  indexed : ∃ tab, JobTable x f tab zs ∧ ∀ v ∈ x.all,
    v.addr ∉ xs.map Event.slot ++ dividers xs ∧ (tab v).addr ∉ xs.map Event.slot ++ dividers xs

theorem Wiring.matchJobs (a : Wiring x f xs zs) (qs rs) (eq : qs.map unpack = xs)
    (hits : List.Forall₂ Sound qs rs) : BoundJobs x f zs (qs.zip rs) := by
  subst xs
  have data := a.assignments
  clear a
  induction hits generalizing zs with
  | nil => cases zs <;> first | contradiction | trivial
  | @cons q r qs rs hit _ ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨p,more⟩ := data
      obtain ⟨_,result⟩ := hit
      have pair := p.pair
      simp only [contacts,unpack,result.loop,Option.map_some,Option.some.injEq,Prod.mk.injEq] at pair
      exact ⟨⟨p.box,pair.1,pair.2,p.west,p.east,p.link,p.header,p.vacant,p.alone,p.outside,p.ports⟩,ih more⟩

theorem repairBridges_runs {s : Mem} {phy : Heap} {j : Bypasses}
    (a : QueueInput s xs f phy) (tracks : Tracks x j f) (wire : Wiring x f xs zs) :
    ∃ t g qs rs ids, repairBridges.Runs (repairArgs s zs) t
      (queueWork xs.length rs+69*xs.length+2) (s.size+2*xs.length) ∧
      Drained xs f g qs rs ∧ BoundJobs x f zs (qs.zip rs) ∧
      Tracks x (installed j zs) t.heap ∧ ∃ tab, JobTable x g tab zs ∧ Inserted tab x g t.heap zs ids := by
  obtain ⟨u,l,r,go,done⟩ := bridgeQueueCoreRoutine_runs a
  have b := wire.matchJobs l r done.order done.hits
  obtain ⟨pend,len⟩ := b.pending done (List.Subset.refl _) wire.apart
  have n : l.length = xs.length := by simpa using congrArg List.length done.order
  rw [List.length_zip,← done.hits.length_eq,min_self,n] at len
  have live : Tracks x j u.heap := tracks.move (fun d i m => done.keep _
    (fun k => wire.free _ (List.mem_append_left _ k) d m)
    (fun k => wire.free _ (List.mem_append_right _ k) d m))
  obtain ⟨tab,rows,off⟩ := wire.indexed
  have keep (i) (m : i ∉ xs.map Event.slot ++ dividers xs) :=
    done.keep i (fun e => m (List.mem_append_left _ e)) (fun e => m (List.mem_append_right _ e))
  have updated := rows.move (g:=u.heap) (fun v m => ⟨keep _ (off v m).1,keep _ (off v m).2⟩)
  obtain ⟨t,ids,run,lanes,out⟩ := installBypassesCoreRoutine_runs
    (s:=⟨ownerArgs zs,u.heap⟩) pend live updated wire.unique wire.boxes rfl rfl
  have sz := go.output_size
  rw [len] at run
  exact ⟨_,_,l,r,ids,(Banks.runs 8 go run).mono (by omega)
    (by change max _ (u.size+xs.length) ≤ _; omega),done,b,lanes,tab,updated,out⟩

end DCH.Unified.Merger.DisjointCoreBack
