module

public import DCH.Merger.Machine.BridgeArchiveWrite
public import DCH.Merger.Machine.BridgeCaller

/-! One FindBridge call now returns the public partner link and records
the two physical incidences required by the next Remove. The two initial facing-shell registers and the caller’s
stable equality-row pointer are parked across the bridge walk. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice BypassTable
open scoped Classical

abbrev Wide := Store (R+R) F
def low (i : Reg) : Fin (R+R) := Fin.castAdd R i
def high (i : Reg) : Fin (R+R) := Fin.natAdd R i

def pullFaces : Script (R+R) F := .seq (assign (.copy (high 0) (low 34))) (assign (.copy (high 1) (low 35)))
def rememberBridge : Routine (R+R) F := .seq (low 5) (Caller.parkCall findAndInstall 5 [0,1,37])
  (.seq (low 5) (pullFaces.code (low 5)) ((recordBridge.code 5).bank R))

def recordCost := (Caller.copy true ([0,1,37] : List Reg) : Script (R+R) F).cost+pullFaces.cost+recordBridge.cost+3

/-- The two private slots attached to each point's stable public locator.
The rows store no geometric oracle. All of them have resident addresses. -/
structure Room (h : Storage) (loc : Point→ℕ) (room : Point→Bool→ℕ) (p : Point) : Prop where
  first : read h (loc p) 7=some (.ptr (room p true))
  second : read h (room p true) 3=some (.ptr (room p false))
  resident : ∀ l,room p l∈h.keys

theorem Slots.room {h : Storage} {handle rooms raw} (s : Slots h handle rooms raw) {loc : Point→ℕ}
    {room : Point→Bool→ℕ} {p : Point} (l : handle=loc p) (r : rooms=room p) : Room h loc room p := by
  subst handle rooms
  refine ⟨s.first,s.second,?_⟩
  intro left
  cases eq : raw left with
  | none => exact Finmap.mem_of_lookup_eq_some (fetch (s.empty left eq)).choose_spec.1
  | some x => exact Finmap.mem_of_lookup_eq_some (fetch (s.used left x eq).edit).choose_spec.1

theorem publish_call_ports {S T : Finset Point} {a b : Cell} {l r : Point}
    (event : BridgeEvent S T l r a.point b.point) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (ls : l∈S) (rt : r∈T) (gp : NoThreeCollinear (S∪T : Finset Point)) (s : Mem)
    {lh rh : ℕ} {beforeL afterL beforeR afterR : List Cell} (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (left : Thread s.heap lh (beforeL++a::afterL)) (right : Thread s.heap rh (beforeR++b::afterR))
    (lpoints : (beforeL++a::afterL).map Cell.point=UpperChain S) (rpoints : (beforeR++b::afterR).map Cell.point=UpperChain T)
    {L R' : List Saved} (ld : SavedRows s false (beforeL++a::afterL) L) (rd : SavedRows s true (beforeR++b::afterR) R')
    (lc : s.reg 0=.ptr a.addr) (rc : s.reg 1=.ptr b.addr) (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (ol : ∀ c∈beforeL++a::afterL,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c∈beforeR++b::afterR,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (live : ∀ c∈beforeR++b::afterR,loc c.point∈s.heap.keys)
    (slotL : ∀ c∈beforeL++a::afterL,Room s.heap loc room c.point)
    (slotR : ∀ c∈beforeR++b::afterR,Room s.heap loc room c.point)
    (apart : ∀ c∈beforeL++a::afterL,∀ k∈beforeR++b::afterR,room c.point true≠room k.point false)
    (extra : Reg→Word) :
    ∃ (e : ExecutedSearch) (u : Wide) (x y : Cell),
      e.finish=(l,r) ∧ Origin e S T a.point b.point (savedLookups S T a.point b.point L R') ∧
      rememberBridge.Runs (s.extend extra) u (recordCost+searchCost e.departed.length) s.size ∧
      x∈beforeL++a::afterL ∧ y∈beforeR++b::afterR ∧ x.point=l ∧ y.point=r ∧
      let out : Data := ⟨a,b,y⟩
      let inc : Data := ⟨b,a,x⟩
      u.heap=inc.paint (out.paint (setField s.heap (loc r) 5 (.ptr (loc l))) (room l true)) (room r false) ∧
      read u.heap (loc r) 5=some (.ptr (loc l)) ∧
      (out.atRow (room l true)).Stored u.heap ∧ (inc.atRow (room r false)).Stored u.heap ∧
      out.Valid S T l true ∧ inc.Valid T S r false ∧
      u.reg (low 30)=.ptr (loc l) ∧ u.reg (low 31)=.ptr (loc r) ∧ u.reg (high 37)=s.reg 37 := by
  obtain ⟨e,t,end_,_,call,ht,link,origin,x,mx,y,my,px,py,tx,ty⟩ :=
    installed_event_contacts event edge ls rt gp s loc left right lpoints rpoints ld rd lc rc lr rr ol or_ live
  subst l r
  obtain ⟨saved,go,holds⟩ := Caller.park_run findAndInstall 5 [0,1,37] extra call
  let v := t.extend saved
  let w := (v.put (low 34) (saved 0)).put (low 35) (saved 1)
  have cp : pullFaces.exec v=some w := by
    have sa : v.reg (high 0)=saved 0 := Fin.addCases_right (motive:=fun _ => Word) (left:=t.reg) (right:=saved) 0
    have sb : (v.put (low 34) (saved 0)).reg (high 1)=saved 1 := (Function.update_of_ne (by decide : high 1≠low 34) (saved 0) v.reg).trans
      (Fin.addCases_right (motive:=fun _ => Word) (left:=t.reg) (right:=saved) 1)
    simp only [pullFaces,Script.exec,assign,Atom.exec,Assignment.eval,sa,sb,Option.bind_some,w]
  have tsize : t.size=s.size := by change t.heap.keys.card=s.heap.keys.card;rw [ht,set_keys]
  have frame (k) (f : Fin 9) (diff : f≠5) : read t.heap k f=read s.heap k f := by
    rw [ht,set_read (live y my)];simp [diff]
  have keys : t.heap.keys=s.heap.keys := ht ▸ set_keys ..
  let oloc := slotL x mx
  let iloc := slotR y my
  have ta : w.base.reg 34=.ptr a.addr := (show w.base.reg 34=saved 0 from rfl).trans ((holds 0 (by simp)).trans lc)
  have tb : w.base.reg 35=.ptr b.addr := (show w.base.reg 35=saved 1 from rfl).trans ((holds 1 (by simp)).trans rc)
  obtain ⟨z,record,write,out_,inc_,portL,portR⟩ := record_bridge_ports w.base a b x y _ _ _ _ tx ty ta tb
    ((frame _ 2 (by decide)).trans (ol x mx)) ((frame _ 2 (by decide)).trans (or_ y my))
    ((frame _ 7 (by decide)).trans oloc.first) ((frame _ 7 (by decide)).trans iloc.first) ((frame _ 3 (by decide)).trans iloc.second)
    (keys ▸ oloc.resident true) (keys ▸ iloc.resident false) (apart x mx y my)
  have final := (recordBridge.code 5).bank_runs w.extra (Script.sound _ 5 record).1
  rw [Store.extend_base] at final
  have batch := Routine.seq_runs (low 5) go (Routine.seq_runs (low 5) (Script.sound _ (low 5) cp).1 final)
  let out : Data := ⟨a,b,y⟩
  let inc : Data := ⟨b,a,x⟩
  have lim : room y.point false∈(out.paint t.heap (room x.point true)).keys := by simpa [Data.paint_keys] using keys ▸ iloc.resident false
  have flag : read z.heap (loc y.point) 5=some (.ptr (loc x.point)) := by
    rw [write]
    exact (inc.paint_frame (j:=loc y.point) (f:=5) lim (.inr (by decide))).trans
      ((out.paint_frame (j:=loc y.point) (f:=5) (keys ▸ oloc.resident true) (.inr (by decide))).trans link)
  exact ⟨e,z.extend w.extra,x,y,end_,origin,batch.mono (by dsimp only [recordCost];omega)
    (by change max s.size (max t.size t.size)≤s.size;rw [tsize];simp),mx,my,rfl,rfl,ht ▸ write,flag,out_,inc_,
      ⟨rt,edge,event⟩,⟨ls,edge,event⟩,portL,portR,
      (show (z.extend w.extra).reg (high 37)=saved 37 by rfl).trans (holds 37 (by simp))⟩

theorem publish_call {S T : Finset Point} {a b : Cell} {l r : Point}
    (event : BridgeEvent S T l r a.point b.point) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (ls : l∈S) (rt : r∈T) (gp : NoThreeCollinear (S∪T : Finset Point)) (s : Mem)
    {lh rh : ℕ} {beforeL afterL beforeR afterR : List Cell} (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (left : Thread s.heap lh (beforeL++a::afterL)) (right : Thread s.heap rh (beforeR++b::afterR))
    (lpoints : (beforeL++a::afterL).map Cell.point=UpperChain S) (rpoints : (beforeR++b::afterR).map Cell.point=UpperChain T)
    {L R' : List Saved} (ld : SavedRows s false (beforeL++a::afterL) L) (rd : SavedRows s true (beforeR++b::afterR) R')
    (lc : s.reg 0=.ptr a.addr) (rc : s.reg 1=.ptr b.addr) (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (ol : ∀ c∈beforeL++a::afterL,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (or_ : ∀ c∈beforeR++b::afterR,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (live : ∀ c∈beforeR++b::afterR,loc c.point∈s.heap.keys)
    (slotL : ∀ c∈beforeL++a::afterL,Room s.heap loc room c.point)
    (slotR : ∀ c∈beforeR++b::afterR,Room s.heap loc room c.point)
    (apart : ∀ c∈beforeL++a::afterL,∀ k∈beforeR++b::afterR,room c.point true≠room k.point false)
    (extra : Reg→Word) :
    ∃ (e : ExecutedSearch) (u : Wide) (x y : Cell),
      e.finish=(l,r) ∧ Origin e S T a.point b.point (savedLookups S T a.point b.point L R') ∧
      rememberBridge.Runs (s.extend extra) u (recordCost+searchCost e.departed.length) s.size ∧
      x∈beforeL++a::afterL ∧ y∈beforeR++b::afterR ∧ x.point=l ∧ y.point=r ∧
      let out : Data := ⟨a,b,y⟩
      let inc : Data := ⟨b,a,x⟩
      u.heap=inc.paint (out.paint (setField s.heap (loc r) 5 (.ptr (loc l))) (room l true)) (room r false) ∧
      read u.heap (loc r) 5=some (.ptr (loc l)) ∧
      (out.atRow (room l true)).Stored u.heap ∧ (inc.atRow (room r false)).Stored u.heap ∧
      out.Valid S T l true ∧ inc.Valid T S r false := by
  obtain ⟨e,u,x,y,fin,origin,run,hx,hy,px,py,heap,link,lslot,rslot,out,inc,_⟩ :=
    publish_call_ports event edge ls rt gp s loc room left right lpoints rpoints ld rd lc rc lr rr ol or_ live slotL slotR apart extra
  exact ⟨e,u,x,y,fin,origin,run,hx,hy,px,py,heap,link,lslot,rslot,out,inc⟩

end DCH.Merger.Physical.BridgeCode.Capture
