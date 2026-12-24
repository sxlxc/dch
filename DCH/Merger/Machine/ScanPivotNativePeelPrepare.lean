module

public import DCH.Merger.Machine.ScanPivotNativePeelRaw
import Mathlib.Tactic

/-! Read the old predecessor handle and transport the cached opposing tangent to it by a paid backwards walk. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Peel
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def clearOther (d : Bool) : Wide :=
  ops [.assignment (.clear (Relay.key (!d))),.assignment (.clear (Relay.value (!d)))]

def solo (d : Bool) (v z : Point) := Relay.renew Relay.empty d v z

theorem clearOther_exec (s : Local) (loc : Point→ℕ) (hit : wallet d=some (v,z)) :
    (clearOther d).exec (Relay.enter s loc wallet)=some (Relay.enter s loc (solo d v z)) := by
  simp only [clearOther,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq]
  refine same_store ?_ rfl
  intro i
  cases d <;> fin_cases i <;> first |rfl|simp [Store.put,Relay.key,Relay.value,Relay.enter,
    Store.extend,book,solo,renew,Relay.empty,hit,Publish.encode];rfl

theorem solo_valid (old : Relay.Valid I wallet) (hit : wallet d=some (v,z)) :
    Relay.Valid I (solo d v z) := by
  intro g y x eq
  by_cases side : g=d
  · subst g
    obtain ⟨rfl,rfl⟩ : v=y ∧ z=x := by simpa [solo,renew] using eq
    exact old _ _ _ hit
  · simp [solo,renew,side,Relay.empty] at eq

theorem solo_next (old : Relay.Valid I wallet) (hit : wallet d=some (v,z))
    (off : exclusive I) (legal : LegalReplace I d p L) (lt : v.1<p.1) :
    Relay.Valid target_ (solo d v z) := by
  intro g y x eq
  by_cases side : g=d
  · subst g
    obtain ⟨rfl,rfl⟩ : v=y ∧ z=x := by simpa [solo,renew] using eq
    obtain ⟨high,ray,hz⟩ := old _ _ _ hit
    have stay : v≠p := fun e => lt.ne (congrArg Prod.fst e)
    have keep : z≠p := by
      rcases Relay.Directed.vertices off ray high.1 with rfl|other
      · exact stay
      exact Ne.symm (distinct off legal.present other.1)
    exact ⟨⟨keep_side high.1 stay,legal.survivors high.2 stay⟩,
      ray.keep legal keep stay,retains_input hz keep⟩
  · simp [solo,renew,side,Relay.empty] at eq

def prepare (d : Bool) : Routine 14 9 :=
  .seq 0 (((load 0 1 4).code 0).bank 4) (.seq 0 (Back.whenSame d) ((clearOther d).code 0))

theorem prepare_runs (initial : Stored D dir l r A B I loc s.heap)
    (tab : Table s.heap I loc f) (arg : s.reg 0=.ptr (loc p))
    (tracked : Tracked I d b p wallet) (off : exclusive I)
    (legal : LegalReplace I d p L)
    (cut : I.visible=left++p::right) (last : left.getLast?=some v)
    (hv : Public I d v) (lt : v.1<p.1) :
    ∃t new_ k,(prepare d).Runs (Relay.enter s loc wallet) (Relay.enter t loc new_)
        (260+180*k) s.size ∧
      t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 ∧
      Relay.Valid I new_ ∧ Relay.Valid target_ new_ ∧ (∃z,new_ d=some (v,z)) ∧
      k+Back.pos new_ target_ d v≤Back.pos wallet I d p+1 := by
  obtain ⟨reg,w⟩ := initial.1.index
  have stage : Staged ⟨reg,s.heap⟩ I dir l r A B loc I.visible :=
    ⟨w.legal,w.roots,w.directory,w.left,w.right,w.unique,w.reserved,w.uniqueHandle,w.separate,
      w.privateHeaders,w.refs,fun _ _ => id⟩
  have links := initial.1.neighbors
  rw [cut,List.map_append,List.map_cons] at links
  have read : FingerTree.Code.read s.heap (loc p) 1=some (Publish.encode loc left.getLast?) := by
    simpa [name,Publish.encode,Option.map_map,Function.comp_def] using links.guards.1
  rw [last] at read
  let c := s.put 4 (.ptr (loc v))
  have ev : (load 0 1 4).exec s=some c := load_exec arg read
  obtain ⟨M,k,path⟩ := Back.walk tracked.valid w.legal off hv.2 hv.1
  obtain ⟨t,body,heap,cur,pkt,dir_⟩ := path.runs (s:=c) stage rfl tab tracked.valid hv.2 arg rfl
  obtain ⟨x,old⟩ := tracked.hit
  obtain ⟨⟨z,hit⟩,fee⟩ := path.travel tracked.valid old w.legal hv.2 lt
  have valid := path.valid tracked.valid w.legal hv.2 hv.1
  have first := Routine.bank_runs _ (book loc wallet) ((load 0 1 4).sound 0 ev).1
  have done_ := ((clearOther d).sound 0 (clearOther_exec t loc hit)).1
  have run := Routine.seq_runs 0 first (Routine.seq_runs 0 body done_)
  have cap : (load 0 1 4 : Small).cost+1+((246+180*k)+1+(clearOther d).cost)≤260+180*k := by
    have a : (load 0 1 4 : Small).cost≤4 := by decide
    have b : (clearOther d).cost≤5 := by cases d <;> decide
    omega
  have size : (Relay.enter t loc M).size=s.size := congrArg Finset.card (congrArg Finmap.keys heap)
  refine ⟨t,_,k,run.mono cap (by rw [size,show c.size=s.size from rfl];simp),
    heap,cur,pkt,dir_,solo_valid valid hit,solo_next valid hit off legal lt,⟨z,by simp [solo,renew]⟩,?_⟩
  simpa [Back.pos,revive,Solo.other_after,hit,solo,renew] using fee

end Zig.Peel

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
